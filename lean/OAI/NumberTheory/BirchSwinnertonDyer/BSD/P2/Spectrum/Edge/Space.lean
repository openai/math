module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Saturate
import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]

variable {M : Arena Op} {D : Market Op d}

/-!
# Contact space

After saturation, quotient the signal algebra by the ideal of
positive elements infinitely marked at base. Here "positive"
means zero augmentation. Confinements lift from facet tags, forming
the spatial structure.

An order structure will come from a possible upgrade of the
saturated tape (`Layer`), on the *same* quotient, also lifting
tags (marks). It is useful to treat both structures on the unital
algebra. The constant term gets frequency zero and extra boundary
conditions. This avoids any finiteness issues with units farther
down the proof; geometric arguments can always handle this one
frequency separately.
-/

structure Space (M : Arena Op) (D : Market Op d) where
  T : Tape M d
  strong : D.Strong T
  source : ∃ T₀, D.Full T₀ ∧ T₀ ⊆ T
  A : Type v
  [comm : CommRing A]
  [alg : Algebra ℚ A]
  aug : A →ₐ[ℚ] ℚ
  π : M.A →ₐ[ℚ] A
  surj : Function.Surjective π
  aug_π (f : M.A) : aug (π f) = M.aug f
  ker (f : M.A) : π f = 0 ↔ M.aug f = 0 ∧ ∀ a, (f,base a) ∈ T

attribute [instance] Space.comm Space.alg
attribute [simp] Space.aug_π

theorem Market.Full.space {U : Tape M d} (hu : D.Full U) :
    ∃ X : Space M D, U ⊆ X.T ∧ ∀ ⦃O g⦄, D.Good U O g → D.Good X.T O g := by
  obtain ⟨T,hut,hg,h⟩ := D.close U
  let I : Ideal M.A := {
    carrier := {f | M.aug f = 0 ∧ ∀ a, (f,base a) ∈ T}
    zero_mem' := ⟨map_zero _, fun _ => h.closed.zero _⟩
    add_mem' := by
      rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
      exact ⟨by simp [hf,hg], fun _ => h.closed.add (hf' _) (hg' _)⟩
    smul_mem' := by
      rintro f g ⟨hg,hg'⟩
      obtain ⟨a,hf⟩ := (hu.based.extend hut) f
      exact ⟨by simp [hg], fun b => by
        simpa using h.closed.mul_base hf (hg' (b-a))⟩
  }
  exact ⟨{
    T := T
    strong := h
    source := ⟨_,hu,hut⟩
    A := M.A ⧸ I
    aug := Ideal.Quotient.liftₐ I M.aug (fun _ h => h.1)
    π := Ideal.Quotient.mkₐ ℚ I
    surj := Ideal.Quotient.mkₐ_surjective ℚ I
    aug_π := fun _ => rfl
    ker := fun _ => Ideal.Quotient.eq_zero_iff_mem
  }, hut,hg⟩

variable {P : Page d} {C : Cut d} {u : Dir d} {a b : ℝ} {f g : M.A}

namespace Market.Closed

variable {T : Tape M d} (h : D.Closed T)
include h

theorem scalar {t : Tag d} {q : ℚ} (ht : q ≠ 0 → ∀ δ, 0 < δ → t.bonus δ ≤ 0) :
    (algebraMap ℚ M.A q, t) ∈ T := by
  by_cases hq : q = 0
  · simpa [hq] using h.zero t
  rw [Algebra.algebraMap_eq_smul_one]
  apply h.smul
  apply h.of_local
  exact Eventually.of_forall fun _ => Eventually.of_forall fun s =>
    Setup.Can.one.span.lower (ht hq s.δ s.dpos)


end Market.Closed

namespace Space

variable (X : Space M D)

lemma closed : D.Closed X.T := X.strong.closed
lemma based : Based X.T := by
  obtain ⟨_,h,h'⟩ := X.source
  exact h.based.extend h'

def scalar (x : X.A) : X.A := algebraMap ℚ X.A (X.aug x)

@[simp] theorem aug_scalar (x : X.A) : X.aug (X.scalar x) = X.aug x := by
  simp [scalar]

/-- Confinement. Constants assigned the zero frequency. -/
def Conf (P : Page d) (x : X.A) (C : Cut d) : Prop :=
  (∃ f, X.π f = x ∧ (f,facet P C) ∈ X.T) ∧ (X.aug x ≠ 0 → 0 ≤ C.b)

variable {X} {x y : X.A}

theorem Conf.mono (hx : X.Conf P x ⟨u,a⟩) (ha : a ≤ b) : X.Conf P x ⟨u,b⟩ :=
  let ⟨_,e,h⟩ := hx.1
  ⟨⟨_, e, X.closed.lower_facet h ha⟩, fun h => (hx.2 h).trans ha⟩

theorem Conf.add (hx : X.Conf P x C) (hy : X.Conf P y C) : X.Conf P (x+y) C := by
  obtain ⟨f,rfl,hf⟩ := hx.1
  obtain ⟨g,rfl,hg⟩ := hy.1
  refine ⟨⟨_,map_add ..,X.closed.add hf hg⟩,?_⟩
  rw [map_add]
  by_cases h : X.aug (X.π f) = 0
  · rw [h,zero_add]; exact hy.2
  · exact fun _ => hx.2 h

theorem Conf.smul (hx : X.Conf P x C) (q : ℚ) : X.Conf P (q • x) C :=
  let ⟨f,e,h⟩ := hx.1
  ⟨⟨_, by simp [e], X.closed.smul h q⟩, fun hs => hx.2 (fun h => hs (by simp [h]))⟩

theorem Conf.neg (hx : X.Conf P x C) : X.Conf P (-x) C := by
  simpa using hx.smul (-1)

theorem Conf.sub (hx : X.Conf P x C) (hy : X.Conf P y C) : X.Conf P (x-y) C := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Conf.mul (hx : X.Conf P x ⟨u,a⟩) (hy : X.Conf P y ⟨u,b⟩) :
    X.Conf P (x*y) ⟨u,a+b⟩ :=
  let ⟨_,e,h⟩ := hx.1
  let ⟨_,e',h'⟩ := hy.1
  ⟨⟨_, by simp [e,e'], X.closed.mul_facet h h'⟩, fun hs =>
    add_nonneg (hx.2 (fun h => hs (by simp [h]))) (hy.2 (fun h => hs (by simp [h])))⟩

theorem conf_const {q : ℚ} (hq : q ≠ 0 → 0 ≤ C.b) : X.Conf P (algebraMap ℚ X.A q) C :=
  ⟨⟨_, AlgHom.commutes .., X.closed.scalar fun h δ hd => by simp [facet,mul_nonneg hd.le (hq h)]⟩,
    fun h => hq (by simpa using h)⟩

theorem Conf.scalar (hx : X.Conf P x C) : X.Conf P (X.scalar x) C := conf_const hx.2

@[simp] theorem conf_zero : X.Conf P 0 C := by
  simpa using conf_const (X := X) (P := P) (C := C) (q := 0) (by simp)

theorem conf_one (hb : 0 ≤ C.b) : X.Conf P 1 C := by
  simpa using conf_const (X := X) (P := P) (C := C) (q := 1) (fun _ => hb)

theorem Conf.shared {Q : Page d} {v : Dir d} (hx : X.Conf P x ⟨u,b⟩)
    (he : ∀ δ : ℝ, 0 ≤ δ →
      P.place (Dir.r.w + δ • u.w) = Q.place (Dir.r.w + δ • v.w)) :
    X.Conf Q x ⟨v,b⟩ :=
  let ⟨_,e,h⟩ := hx.1
  ⟨⟨_,e,facet_shared he b ▸ h⟩,hx.2⟩

theorem conf_π (hf : M.aug f = 0) (ht : (f,facet P C) ∈ X.T) :
    X.Conf P (X.π f) C := ⟨⟨_,rfl,ht⟩,by simp [hf]⟩

theorem Conf.zero (hx : X.Conf P x C) (hy : X.Conf P x (-C)) (ha : X.aug x = 0) : x = 0 := by
  obtain ⟨f,hf,hf'⟩ := hx.1
  obtain ⟨g,hg,hg'⟩ := hy.1
  have h := (X.ker (f-g)).mp (by simp [hf,hg])
  have hf0 : M.aug f = 0 := by simpa [← hf] using ha
  rw [← hf, X.ker]
  refine ⟨hf0,fun a => ?_⟩
  have hg0 : M.aug g = 0 := by simpa [← hg] using ha
  exact X.closed.transfer X.based hf0 (by simp [hg0])
    (by simpa [sub_eq_add_neg] using h.2 a) hf' (X.closed.neg hg')

/-- Split over any finite cover by cells. -/
theorem split {J : Type} [Fintype J] {R : J → Cell d}
    (hc : Cover R) (ha : X.aug x = 0) (P : Page d) :
    ∃ F : J → M.A, (∑ j, X.π (F j)) = x ∧ (∀ j, M.aug (F j) = 0) ∧
      ∀ j, Facets X.T (F j) P (R j) := by
  obtain ⟨f,rfl⟩ := X.surj x
  obtain ⟨_,hs,hsx⟩ := X.source
  obtain ⟨h,hh⟩ := hs.based f
  let e := Fintype.equivFin J
  have hce : Cover (R ∘ e.symm) :=
    Eventually.mono hc fun _ hx h => by simpa [e.symm.surjective.exists] using hx h
  let q : Request M d := ⟨f,by simpa using ha, h,P,_,_,hce⟩
  obtain ⟨y,hy⟩ := hs.split q hh
  refine ⟨fun j => M.X (y (e j)), ?_,fun _ => M.aug_X _, fun j C hc =>
    hsx (hy (q.facets y (e j) C (by simpa [q])))⟩
  have hz : X.π (q.diff y) = 0 :=
    (X.ker _).mpr ⟨q.diff_pos y,fun a => hsx (hy (q.high y a))⟩
  rw [Request.diff,lc_one,map_sub,map_sum,sub_eq_zero] at hz
  exact (e.sum_comp _).trans hz

/-- Cut piece y of x. Unit goes into y if on dividing hyperplane. -/
def Piece (X : Space M D) (P : Page d) (C : Cut d) (x y : X.A) : Prop :=
  X.Conf P y C ∧ X.Conf P (x-y) (-C) ∧ (0 ≤ C.b → X.aug y = X.aug x)

theorem Conf.piece (h : X.Conf P x C) : X.Piece P C x x :=
  ⟨h,by simp, fun _ => rfl⟩

theorem Conf.piece_zero (h : X.Conf P x (-C)) (ha : 0 ≤ C.b → X.aug x = 0) :
    X.Piece P C x 0 := ⟨conf_zero,by simpa, fun hb => by simp [ha hb]⟩

theorem Piece.aug (h : X.Piece P C x y) :
    X.aug y = if 0 ≤ C.b then X.aug x else 0 := by
  split
  · exact h.2.2 ‹_›
  · exact not_ne_iff.mp (mt h.1.2 ‹_›)

theorem Piece.unique {z : X.A} (h : X.Piece P C x y) (hz : X.Piece P C x z) :
    y = z := by
  apply sub_eq_zero.mp
  apply (h.1.sub hz.1).zero
  · simpa using hz.2.1.sub h.2.1
  · simp [h.aug,hz.aug]

theorem Piece.add {x' y' : X.A} (h : X.Piece P C x y) (h' : X.Piece P C x' y') :
    X.Piece P C (x+x') (y+y') := by
  refine ⟨h.1.add h'.1, ?_, fun hb => by simp [h.2.2 hb, h'.2.2 hb]⟩
  rw [add_sub_add_comm]
  exact h.2.1.add h'.2.1

theorem Piece.smul (h : X.Piece P C x y) (q : ℚ) : X.Piece P C (q • x) (q • y) :=
  ⟨h.1.smul q, by simpa [smul_sub] using h.2.1.smul q, fun hb => by simp [h.2.2 hb]⟩

theorem scalar_piece (x : X.A) :
    X.Piece P C (X.scalar x) (if 0 ≤ C.b then X.scalar x else 0) := by
  split
  · exact (conf_const fun _ => ‹_›).piece
  · exact (conf_const fun _ => neg_nonneg.mpr (not_le.mp ‹_›).le).piece_zero
      fun hh => (‹¬ 0 ≤ C.b› hh).elim

theorem piece_exists (x : X.A) : ∃ y, X.Piece P C x y := by
  let z := x - X.scalar x
  let R (b : Bool) : Cell d := {cond b C (-C)}
  have h : Cover R := by
    apply (withDensity_absolutelyContinuous ..).ae_le
    filter_upwards [C.u.ae_ne C.b] with p hp h
    rcases hp.lt_or_gt with hp|hp
    · exact ⟨true,by simp [R,h,hp]⟩
    · exact ⟨false,by simp [R,h,hp]⟩
  have hz : X.aug z = 0 := by simp [z]
  obtain ⟨F,hf,ha,ht⟩ := split h hz P
  have hp : X.Piece P C z (X.π (F true)) := by
    rw [Fintype.sum_bool] at hf
    exact ⟨conf_π (ha _) (ht true _ (by simp [R])),
      by simpa [← hf] using conf_π (ha _) (ht false (-C) (by simp [R])),
      by simp [ha,hz]⟩
  have hp' := hp.add (scalar_piece x)
  rw [show z + X.scalar x = x by simp [z]] at hp'
  exact ⟨_, hp'⟩

opaque project (X : Space M D) (P : Page d) (C : Cut d) :
    {p : X.A →ₗ[ℚ] X.A // ∀ x, X.Piece P C x (p x)} := by
  choose p hp using piece_exists (X := X) (P := P) (C := C)
  exact ⟨⟨⟨p, fun x y => (hp _).unique ((hp x).add (hp y))⟩,
    fun q x => (hp _).unique ((hp x).smul q)⟩, hp⟩

def proj (X : Space M D) (P : Page d) (C : Cut d) := (X.project P C).val

theorem piece_proj : X.Piece P C x (X.proj P C x) := (project ..).property x

theorem Piece.proj (h : X.Piece P C x y) : X.proj P C x = y :=
  piece_proj.unique h

theorem conf_proj : X.Conf P (X.proj P C x) C := piece_proj.1

theorem conf_rest : X.Conf P (x-X.proj P C x) (-C) := piece_proj.2.1

theorem Conf.fix (h : X.Conf P x C) : X.proj P C x = x := h.piece.proj

theorem Conf.kill (h : X.Conf P x (-C)) (ha : X.aug x = 0) : X.proj P C x = 0 :=
  (h.piece_zero (fun _ => ha)).proj

theorem aug_proj : X.aug (X.proj P C x) = if 0 ≤ C.b then X.aug x else 0 :=
  piece_proj.aug

theorem proj_pos (ha : X.aug x = 0) : X.aug (X.proj P C x) = 0 := by simp [aug_proj,ha]

theorem proj_scalar :
    X.proj P C (X.scalar x) = if 0 ≤ C.b then X.scalar x else 0 :=
  (scalar_piece x).proj

theorem proj_neg (ha : X.aug x = 0) (C : Cut d) :
    X.proj P (-C) x = x - X.proj P C x := by
  refine Piece.proj ⟨conf_rest, ?_, ?_⟩
  · simpa using (conf_proj (P := P) (C := C) (x := x))
  · simp [aug_proj,ha]

theorem signs (S : Cell d) (ha : X.aug x = 0) (P : Page d) :
    ∃ F : (S → Bool) → M.A, (∑ i, X.π (F i)) = x ∧
      Facets X.T (F (fun _ => true)) P S ∧
      ∀ i C (hc : C ∈ S), X.proj P C (X.π (F i)) =
        cond (i ⟨C,hc⟩) (X.π (F i)) 0 := by
  let r (i : S → Bool) (j : S) := cond (i j) j.val (-j.val)
  let R (i) := S.attach.image (r i)
  have hr : Cover R := by
    apply (withDensity_absolutelyContinuous ..).ae_le
    filter_upwards [(eventually_all_finset S).mpr fun C _ => C.u.ae_ne C.b]
      with x hx h
    let i (j : S) : Bool := decide (j.val.u x < j.val.b)
    refine ⟨i,h,fun C hc => ?_⟩
    obtain ⟨⟨j,hj⟩,_,rfl⟩ := Finset.mem_image.mp hc
    rcases (hx j hj).lt_or_gt with hj'|hj'
    · simp [r,i,hj']
    · simpa [r,i,hj'.not_gt]
  obtain ⟨F,hf,ha',ht⟩ := split hr ha P
  have he i C (hc : C ∈ S) := ht i _ (Finset.mem_image_of_mem (r i) (S.mem_attach ⟨C,hc⟩))
  refine ⟨F,hf,he (fun _ => true),fun i C hc => ?_⟩
  have hg := conf_π (ha' _) (he i C hc)
  unfold r at hg
  cases hh : i ⟨C,hc⟩ <;> rw [hh] at hg
  · exact hg.kill (by simp [ha'])
  · exact hg.fix

theorem proj_comm (x : X.A) (C C' : Cut d) :
    X.proj P C (X.proj P C' x) = X.proj P C' (X.proj P C x) := by
  obtain ⟨F,hf,_,he⟩ := signs {C,C'} (show X.aug (x-X.scalar x) = 0 by simp) P
  rw [← sub_add_cancel x (X.scalar x),←hf]
  simp only [map_add,map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i C' (by simp),he i C (by simp)]
    cases h : i ⟨C,by simp⟩ <;> cases h' : i ⟨C',by simp⟩ <;>
      simp [he i C (by simp),he i C' (by simp),h,h']
  · rw [proj_scalar,proj_scalar]
    split_ifs <;> simp [proj_scalar, *]

theorem Conf.proj (h : X.Conf P x C) (C' : Cut d) :
    X.Conf P (X.proj P C' x) C := by
  rw [← h.fix,proj_comm]
  exact conf_proj

/-- Confined in a cell. -/
def In (X : Space M D) (P : Page d) (x : X.A) (R : Cell d) : Prop :=
  ∀ C ∈ R, X.Conf P x C

variable {R : Cell d}

theorem In.proj (h : X.In P x R) (C : Cut d) : X.In P (X.proj P C x) R :=
  fun _ hc => (h _ hc).proj C

theorem In.sub (h : X.In P x R) (h' : X.In P y R) : X.In P (x-y) R :=
  fun _ hc => (h _ hc).sub (h' _ hc)

theorem In.scalar (h : X.In P x R) : X.In P (X.scalar x) R :=
  fun _ hc => (h _ hc).scalar

@[simp] theorem in_empty : X.In P x ∅ := by simp [In]

@[simp] theorem in_singleton : X.In P x {C} ↔ X.Conf P x C := by simp [In]

@[simp] theorem in_insert : X.In P x (insert C R) ↔ X.Conf P x C ∧ X.In P x R := by
  simp [In]

theorem rep_pos (h : X.π f = x) (ha : X.aug x = 0) : M.aug f = 0 := by
  rw [← X.aug_π,h,ha]

/-- Projection to cell, retaining unit on closed cell. -/
def part (X : Space M D) (P : Page d) (R : Cell d) : X.A →ₗ[ℚ] X.A :=
  Finset.noncommProd (β := Module.End ℚ X.A) R (X.proj P)
    (fun _ _ _ _ _ => LinearMap.ext fun _ => proj_comm ..)

@[simp] theorem part_empty : X.part P ∅ x = x := by simp [part]

theorem part_insert (hc : C ∉ R) :
    X.part P (insert C R) x = X.proj P C (X.part P R x) := by
  rw [part, Finset.noncommProd_insert_of_notMem _ _ _ _ hc]
  rfl

theorem in_part : X.In P (X.part P R x) R := by
  induction R using Finset.induction with
  | empty => simp
  | insert _ _ hc ih => rw [part_insert hc, in_insert]; exact ⟨conf_proj, ih.proj _⟩

theorem In.fix (h : X.In P x R) : X.part P R x = x := by
  induction R using Finset.induction with
  | empty => simp
  | insert _ _ hc ih =>
    obtain ⟨h,h'⟩ := in_insert.mp h
    rw [part_insert hc, ih h', h.fix]

theorem Conf.part (h : X.Conf P x C) (R : Cell d) : X.Conf P (X.part P R x) C := by
  induction R using Finset.induction with
  | empty => simpa
  | insert _ _ hc ih => rw [part_insert hc]; exact ih.proj _

theorem part_pos (ha : X.aug x = 0) (R : Cell d) : X.aug (X.part P R x) = 0 := by
  induction R using Finset.induction with
  | empty => simpa
  | insert _ _ hc ih => rw [part_insert hc]; exact proj_pos ih

theorem proj_part : X.proj P C (X.part P R x) = X.part P R (X.proj P C x) := by
  induction R using Finset.induction with
  | empty => simp
  | insert _ _ hc ih => rw [part_insert hc,proj_comm,ih,part_insert hc]

/-- Any finite list of facets holding in the quotient
can be merged on one representative. -/
theorem In.merge (h : X.In P x R) (ha : X.aug x = 0) :
    ∃ f, X.π f = x ∧ Facets X.T f P R := by
  obtain ⟨F,hf,ht,he⟩ := signs R ha P
  refine ⟨_,?_,ht⟩
  have h' : X.In P (X.π (F (fun _ => true))) R := fun C hc => by
    rw [← (show X.proj P C _ = X.π (F (fun _ => true)) from he (fun _ => true) C hc)]
    exact conf_proj
  rw [← h.fix, ← hf,map_sum, Finset.sum_eq_single_of_mem (fun _ => true)
    (Finset.mem_univ _),h'.fix]
  intro i _ hi
  obtain ⟨⟨C,hc⟩,hn⟩ := Function.ne_iff.mp hi
  have hz : X.proj P C (X.π (F i)) = 0 := by
    simpa [show i ⟨C,hc⟩ = false from Bool.eq_false_iff.mpr hn] using he i C hc
  rw [← Finset.insert_erase hc, part_insert (Finset.notMem_erase _ _)]
  rw [proj_part,hz,map_zero]

theorem In.vanish (h : X.In P x R) (ha : X.aug x = 0)
    (he : ∀ z, z ∉ region D.a R) : x = 0 := by
  obtain ⟨f,hf,ht⟩ := h.merge ha
  rw [← hf, X.ker]
  have ha := rep_pos hf ha
  refine ⟨ha, fun b => ?_⟩
  obtain ⟨_,hm⟩ := X.based f
  exact X.closed.compare X.based ha hm ht fun z hz => (he z hz).elim

theorem In.bound (h : X.In P x R)
    (he : ∀ z ∈ region D.a R, C.u z ≤ C.b) (hb : X.aug x ≠ 0 → 0 ≤ C.b) :
    X.Conf P x C := by
  have hp : X.In P (x-X.proj P C x) (insert (-C) R) :=
    in_insert.mpr ⟨conf_rest,h.sub (h.proj _)⟩
  have ha : X.aug (x-X.proj P C x) = 0 := by
    by_cases hx : X.aug x = 0
    · simp [aug_proj,hx]
    · simp [aug_proj,hb hx]
  have hv := hp.vanish ha fun z hz => by
    simp at hz
    exact hz.1.not_ge (he z hz.2)
  rw [sub_eq_zero.mp hv]
  exact conf_proj

/-- Separation at adjacent cuts: positives cannot be on boundary.
For strictly separated cuts the constant case is automatic. -/
theorem Conf.kill_le (h : X.Conf P x ⟨-u,-a⟩) (ha : X.aug x = 0) (hb : b ≤ a) :
    X.proj P ⟨u,b⟩ x = 0 :=
  (h.mono (neg_le_neg hb)).kill ha

theorem Conf.kill_lt (h : X.Conf P x ⟨-u,-a⟩) (hb : b < a) :
    X.proj P ⟨u,b⟩ x = 0 := by
  apply Piece.proj
  apply Conf.piece_zero (h.mono (neg_le_neg hb.le))
  intro h0
  by_contra ha
  exact (lt_of_le_of_lt h0 hb).not_ge (neg_nonneg.mp (h.2 ha))

theorem Conf.pow (h : X.Conf P x ⟨u,b⟩) (n : ℕ) : X.Conf P (x^n) ⟨u,n*b⟩ := by
  induction n with
  | zero => simp; exact conf_one le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

variable {I : Type*} {s : Finset I} {v : I → X.A}

theorem conf_sum (h : ∀ i ∈ s, X.Conf P (v i) C) : X.Conf P (∑ i ∈ s, v i) C :=
  Finset.sum_induction _ (fun x => X.Conf P x C) (fun _ _ => Conf.add) conf_zero h

theorem conf_prod {w : I → ℝ} (h : ∀ i ∈ s, X.Conf P (v i) ⟨u,w i⟩) :
    X.Conf P (∏ i ∈ s, v i) ⟨u,∑ i ∈ s, w i⟩ := by
  induction s using Finset.induction with
  | empty => simp; exact conf_one le_rfl
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Space

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
