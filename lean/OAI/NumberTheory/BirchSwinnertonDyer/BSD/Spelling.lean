module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc

/-!
# Generation of forms on affine charts

For ordinary algebraic forms and good base. We work directly with
differential expressions in the entire ambient ring of Raw fields;
after clearing denominators we patch using unit ideal expressions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}

section
variable (X)

lemma iso_probe_gpt [X.Aff] : IsIso (X.probe X.gpt) := by
  apply (prop_probe_iff (MorphismProperty.isomorphisms _) _).mpr
  apply (isIso_scheme_iff _).mpr
  exact X.univ_gpt

variable [IsAffine X.scheme.left]

@[instance_reducible]
def entire : X.AffChart :=
  letI : X.Aff := ⟨inferInstance⟩
  have := X.iso_probe_gpt
  ⟨X.Func, algebraMap R _, X.gpt, inferInstance⟩

lemma opens_entire : X.entire.opens = ⊤ := by
  let : X.Aff := ⟨inferInstance⟩
  -- All probes factor
  ext p
  obtain ⟨_, _, _, x, rfl⟩ := exists_support_field p
  refine iff_of_true ((X.entire.contains_iff x).mp ?_) True.intro
  rw [← map_eval_gpt x]
  exact X.entire.contains_map_pt _ _

lemma mem_entire (x : X.All) : x ∈ X.entire.region := by
  rw [AffChart.mem_region', opens_entire]; trivial

lemma region_entire : X.entire.region = Set.univ := Set.eq_univ_of_forall X.mem_entire

lemma value_entire (a : X.Func) :
    X.entire.value a = fun x => X.eval x.pt a := by
  let : X.Aff := ⟨inferInstance⟩
  funext x
  rw [X.entire.value_eq (X.mem_entire x)]
  exact DFunLike.congr_fun (X.entire.map_inj ((X.entire.map_lift _).trans
    (map_eval_gpt x.pt).symm)) a

end

lemma AlgAt.ratio {f : X.All → ℂ} {x} (h : AlgAt f x) (c : X.AffChart)
    (hx : x ∈ c.region) :
    ∃ s t, c.value s x ≠ 0 ∧ f * c.value s =ᶠ[𝓝 x] c.value t := by
  obtain ⟨s,a,k,e⟩ := h.exists_away c hx
  obtain ⟨n,t,ht⟩ := c.extend_away s a
  refine ⟨s ^ n,t,?_,?_⟩
  · rw [c.value_pow hx]
    exact pow_ne_zero _ ((c.mem_region_away _ _).mp k)
  filter_upwards [(c.away s).region_mem k, c.region_mem hx] with y ky hy
  rw [Pi.mul_apply,c.value_pow hy,e ky,ht y ky]

end BSD.Common.Sch

open BSD.Common

namespace BSD.Plate.QP

open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {X Y : QP R}
variable {x : X.space.All} {α β : X.Raw}

inductive Printed (X : QP R) (c : X.space.AffChart) : X.Raw → Prop
  | fn (a : c.S) : Printed X c (X.fn (c.value a))
  | add {α β : X.Raw} : Printed X c α → Printed X c β → Printed X c (α+β)
  | df {α : X.Raw} (a : c.S) : Printed X c α → Printed X c (X.df (c.value a) * α)

namespace Printed

variable {c : X.space.AffChart}

lemma zero : X.Printed c 0 := by simpa using fn (X := X) (c := c) 0

lemma smul (h : X.Printed c α) (a : c.S) :
    X.Printed c (c.value a • α) := by
  induction h with
  | fn b =>
    rw [← fn_mul, ← map_mul, ← c.value_mul]
    exact .fn _
  | add _ _ ih ik => rw [smul_add]; exact ih.add ik
  | df _ _ ih => rw [← mul_smul_comm]; exact ih.df _

def Near (X : QP R) (c : X.space.AffChart) (x : X.space.All) (α : X.Raw) : Prop :=
  ∃ s, c.value s x ≠ 0 ∧ ∃ β, X.Printed c β ∧ X.Match (𝓝 x) (c.value s • α) β

namespace Near

variable {f : X.space.All → ℂ}

lemma fn (hx : x ∈ c.region) (hf : Sch.AlgAt f x) :
    Near X c x (X.fn f) := by
  obtain ⟨s,t,k,e⟩ := hf.ratio c hx
  refine ⟨s,k,_,Printed.fn t,?_⟩
  rw [← mul_fn, ← map_mul]
  exact .fn e

lemma congr (h : Near X c x α) (e : X.Match (𝓝 x) β α) :
    Near X c x β :=
  let ⟨s,k,_,m,f⟩ := h
  ⟨s,k,_,m,(e.smul .rfl).trans f⟩

lemma add (h : Near X c x α) (k : Near X c x β) : Near X c x (α+β) := by
  obtain ⟨s,u,_,m,e⟩ := h
  obtain ⟨t,v,_,n,f⟩ := k
  refine ⟨s*t, ?_, _, (m.smul t).add (n.smul s), ?_⟩
  · rw [c.value_mul,Pi.mul_apply]; exact mul_ne_zero u v
  rw [smul_add]
  refine Match.add ?_ ?_
  · rw [mul_comm s,c.value_mul,mul_smul]; exact e.smul .rfl
  · rw [c.value_mul,mul_smul]; exact f.smul .rfl

lemma ratio_df (hx : x ∈ c.region) (hf : Sch.AlgAt f x)
    {s t : c.S} (e : f * c.value s =ᶠ[𝓝 x] c.value t) :
    X.Match (𝓝 x) (c.value (s*s) • X.df f)
      (c.value s • X.df (c.value t) + c.value (-t) • X.df (c.value s)) := by
  filter_upwards [hf.eventually, c.region_mem hx, e.eventually_nhds] with y hy ky ey
  have d := (FiberReg.of_algAt hy).df_mul (.of_algAt (c.algAt ky s))
  rw [X.df_congr (x := y) (ey.filter_mono (X.thread_le .alg y))] at d
  simp only [c.value_mul,c.value_neg,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.smul_apply']
  rw [d,smul_add,smul_smul,smul_smul,← ey.self_of_nhds,Pi.mul_apply,mul_comm (f y),
    neg_smul,add_neg_cancel_right]

lemma df (hx : x ∈ c.region) (hf : Sch.AlgAt f x) (h : Near X c x α) :
    Near X c x (X.df f * α) := by
  obtain ⟨u,l,_,m,k⟩ := h
  obtain ⟨s,t,p,e⟩ := hf.ratio c hx
  refine ⟨s*s*u,?_,_, ((m.df t).smul s).add ((m.df s).smul (-t)), ?_⟩
  · simp only [c.value_mul, Pi.mul_apply]
    exact mul_ne_zero (mul_ne_zero p p) l
  rw [c.value_mul,mul_smul,← mul_smul_comm, ← smul_mul_assoc,
    ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul]
  exact (ratio_df hx hf e).mul k

lemma clear (hx : x ∈ c.region) (h : (Boundary.none X).Valid .alg α x) :
    ∃ s, X.Printed c (c.value s • α) ∧ c.value s x ≠ 0 := by
  obtain ⟨s,k,β,m,e⟩ := h.induct_none (Near X c x) (fn hx) add (df hx) congr
  obtain ⟨t,ht,w⟩ := c.exists_away_region hx e.eventual
  refine ⟨t*s,?_,?_⟩
  · rw [c.value_mul,mul_smul]
    have g : c.value t • (c.value s • α) = c.value t • β := by
      funext y
      rw [Pi.smul_apply', Pi.smul_apply' (x := β)]
      by_cases ky : c.value t y = 0
      · simp [ky]
      rw [w y ((c.mem_region_away _ _).mpr ky)]
    exact g.symm ▸ m.smul t
  · rw [c.value_mul,Pi.mul_apply]
    exact mul_ne_zero ((c.mem_region_away _ _).mp ht) k

end Near

lemma on_region [GoodBase R] (h : ∀ x ∈ c.region, (Boundary.none X).Valid .alg α x) :
    X.Printed c (c.value 1 • α) := by
  refine c.one_of_local (fun s => X.Printed c (c.value s • α)) ?_ ?_ ?_
    (fun _ hx => Near.clear hx (h _ hx))
  · rw [c.value_zero,zero_smul]; exact zero
  · intro _ _ f g
    rw [c.value_add,add_smul]; exact f.add g
  · intro _ _ f
    rw [c.value_mul,mul_smul]; exact f.smul _

lemma valid (h : X.Printed c α) (hx : x ∈ c.region) :
    (Boundary.none X).Valid .alg α x := by
  induction h with
  | fn a => exact .fn (c.algAt hx a)
  | add _ _ ih ik => exact ih.add ik
  | df a _ ih => exact .mul (.df (c.algAt hx a)) ih

lemma entire [IsAffine X.space.scheme.left] [GoodBase R]
    (h : ∀ x, (Boundary.none X).Valid .alg α x) :
    X.Printed X.space.entire α := by
  have e : X.space.entire.value 1 = 1 :=
    funext fun x => X.space.entire.value_one (X.space.mem_entire x)
  simpa only [e, one_smul] using on_region (c := X.space.entire) (fun x _ => h x)

lemma spelling (h : X.Printed c α) (n : ℕ) :
    ∃ L : List (c.S × (Fin n → c.S)),
      (L.map fun t => X.fn (c.value t.1) *
        (List.ofFn fun i => X.df (c.value (t.2 i))).prod).sum = X.part n α := by
  induction h generalizing n with
  | fn a =>
    cases n with
    | zero =>
      refine ⟨[(a,fun _ => a)],?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        List.ofFn_zero,List.prod_nil,mul_one,Nat.cast_zero]
      exact (X.deg_fn _).eq.symm
    | succ n => exact ⟨[], ((X.deg_fn _).zero_of_ne (by omega)).symm⟩
  | add _ _ ih ik =>
    obtain ⟨L,h⟩ := ih n; obtain ⟨M,k⟩ := ik n
    exact ⟨L ++ M, by rw [List.map_append,List.sum_append,h,k,map_add]⟩
  | df a _ ih =>
    rw [(X.deg_df _).part_mul]
    cases n with
    | zero =>
      rw [X.tint.nonneg (by decide : (↑(0 : ℕ) - 1 : ℤ) < 0), mul_zero]
      exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨L,h⟩ := ih n
      refine ⟨L.map (fun t => (t.1,Fin.cons a t.2)),?_⟩
      rw [Nat.cast_succ,add_sub_cancel_right,← h]
      clear h
      induction L with
      | nil => simp
      | cons t L ik =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
          mul_add,ik]
        simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.prod_cons]
        rw [fn_mul,fn_mul,mul_smul_comm]

end Printed

variable [GoodBase R]

lemma exists_spelling_on (c : X.space.AffChart) {n : ℕ}
    (h : ∀ x ∈ c.region, (Boundary.none X).Valid .alg α x)
    (hd : X.Deg n α) :
    ∃ L : List (c.S × (Fin n → c.S)), ∀ x ∈ c.region,
      (L.map fun t => X.fn (c.value t.1) *
        (List.ofFn fun i => X.df (c.value (t.2 i))).prod).sum x = α x := by
  obtain ⟨L,e⟩ := (Printed.on_region h).spelling n
  refine ⟨L,fun x hx => ?_⟩
  rw [e,X.part_apply,Pi.smul_apply',c.value_one hx,one_smul]
  exact (X.deg_iff.mp hd x).eq

variable [IsAffine X.space.scheme.left] [IsAffine Y.space.scheme.left]

lemma exists_spelling {n : ℕ}
    (h : ∀ x, (Boundary.none X).Valid .alg α x) (hd : X.Deg n α) :
    ∃ L : List (X.space.Func × (Fin n → X.space.Func)),
      (L.map fun t => X.fn (fun x => X.space.eval x.pt t.1) *
        (List.ofFn fun i => X.df (fun x => X.space.eval x.pt (t.2 i))).prod).sum = α := by
  obtain ⟨L,e⟩ := (Printed.entire h).spelling n
  refine ⟨L,?_⟩
  simp only [Sch.value_entire] at e
  exact e.trans hd

variable (u : X ⟶ Y) [IsClosedImmersion u.hom.scheme.left]

lemma Hom.lift_valid (h : ∀ x, (Boundary.none X).Valid .alg α x) :
    ∃ β, (∀ y, (Boundary.none Y).Valid .alg β y) ∧ u.raw β = α := by
  have p := Printed.entire h
  clear h
  have lift (a : X.space.entire.S) :
      ∃ f : Y.space.All → ℂ, (∀ y, Sch.AlgAt f y) ∧
        f ∘ u.hom.allApp = X.space.entire.value a := by
    have k : X.space.entire.Above u.hom Y.space.entire := by
      rw [Sch.AffChart.Above, Sch.opens_entire, Sch.opens_entire]; rfl
    obtain ⟨b,rfl⟩ := k.surjective_map a
    exact ⟨_, fun y => Y.space.entire.algAt (Y.space.mem_entire y) b,
      funext fun x => k.mapsTo.value b (X.space.mem_entire x)⟩
  induction p with
  | fn a =>
    obtain ⟨f,hf,e⟩ := lift a
    exact ⟨_, fun y => .fn (hf y), by rw [u.raw_fn,e]⟩
  | add _ _ ih ik =>
    obtain ⟨_,h,rfl⟩ := ih
    obtain ⟨_,k,rfl⟩ := ik
    exact ⟨_,fun y => (h y).add (k y),map_add ..⟩
  | df a _ ih =>
    obtain ⟨f,hf,e⟩ := lift a
    obtain ⟨_,h,rfl⟩ := ih
    have g : u.raw (Y.df f) = X.df (f ∘ u.hom.allApp) :=
      funext fun _ => (FiberReg.of_algAt (hf _)).raw_df _
    exact ⟨_,fun y => .mul (.df (hf y)) (h y), by rw [map_mul,g,e]⟩

lemma Hom.surjective_formsPull_Γ :
    Function.Surjective
      (((Boundary.none X).formsPull (Boundary.none Y) .alg u
        (Boundary.mapsTo_none _ _)).Γ) := by
  intro b
  obtain ⟨_,h,rfl⟩ := (Boundary.none X).exists_sec .alg b
  obtain ⟨_,k,rfl⟩ := u.lift_valid h
  exact ⟨_, ((Boundary.none X).actsPull ..).sec k⟩

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
