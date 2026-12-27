module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Serre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore

/-!
# A Baer criterion for raw injectives

Given a class of generators, test extension only on subsheaves
of these generators.

Proof: map I into an injective J and then quotient (as graded)
by a maximal subobject disjoint from the image of I. Now I is
essential in the result C (no nontrivial disjoint subobject).
The extension test implies this last inclusion is surjective:
any homogeneous map from a generator to C lands in I, since we
can subtract off a map to I agreeing on the preimage of I,
leaving an image disjoint from I. Thus I is a retract of J.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open BSD.Plate
variable {X : Land} {A C I : Box X} {i : ℤ}

/-- Every homogeneous germ is the image of a germ in a generator,
via a homogeneous map shiftable to that degree. -/
@[expose]
def GermGen (P : Box X → Prop) : Prop :=
  ∀ A : Box X, ∀ x i t, (A.stalk x).Deg i t →
    ∃ G, P G ∧ ∃ u : G.raw A, (G.raw A).Deg i u ∧ ∃ b, u x b = t

/-- Extension test. -/
@[expose]
def BaerTest (I G : Box X) : Prop :=
  ∀ (S : G.Sub) i (u : S.sub.raw I), (S.sub.raw I).Deg i u →
    ∃ v : G.raw I, v.comp S.ι = u

open Noeth

theorem BaerTest.extend_deg (h : BaerTest I A) (S : A.Sub)
    {u : S.sub.raw I} (d : (S.sub.raw I).Deg i u) :
    ∃ v : A.raw I, (A.raw I).Deg i v ∧ v.comp S.ι = u := by
  obtain ⟨v,rfl⟩ := h S _ u d
  refine ⟨_, DG.deg_part _ i v, ?_⟩
  exact (by simpa using (mulPair.part_right S.closed_ι.deg i v).symm :
    ((A.raw I).part i v).comp S.ι = (S.sub.raw I).part i (v.comp S.ι)).trans d.eq

private def Clear (e : I.raw C) (S : C.asGraded.Sub) : Prop :=
  ∀ x t, e x t ∈ S x → t = 0

private theorem maximal_clear {e : I.raw C} (m : e.Monic) :
    ∃ S, Maximal (Clear e) S := by
  have bot : Clear e ⊥ := fun x _ h => m x (by rw [map_zero]; exact h)
  refine (zorn_le_nonempty₀ {S | Clear e S} ?_ ⊥ bot).imp (fun _ h => h.2)
  intro c cle ch y hy
  have : Nonempty c := ⟨⟨y,hy⟩⟩
  refine ⟨⨆ i : c, i.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z,hz⟩⟩
  intro x t h
  obtain ⟨i,h⟩ := (Sub.mem_iSup_of_directed ch.directedOn.directed_val).mp h
  exact cle i.property x t h

private theorem essential (I : Box X) :
    ∃ J : Box X, J.Inj ∧ ∃ C : Box X, ∃ a : I.raw J, ∃ q : J.raw C,
      let e := q.comp a
      (I.raw C).Deg 0 e ∧ e.Monic ∧ ∀ T, Clear e T → T ≤ ⊥ := by
  obtain ⟨S,hS,max⟩ := maximal_clear I.monic_embed
  let q : I.resolve.raw S.quot :=
    raw.ofDeg (i:=0) (fun x => S.π x) (fun x => map_add _) (raw.deg_iff'.mp S.closed_π.deg) S.π.gl
  have dq : (I.resolve.raw _).Deg 0 q := raw.deg_ofDeg ..
  refine ⟨I.resolve,I.inj_resolve,S.quot,I.embed,q,
    raw.deg_comp dq I.closed_embed.deg,?_,?_⟩
  · intro x
    exact (injective_iff_map_eq_zero _).mpr fun t h => hS x t ((S.π_eq_zero _ _).mp h)
  intro T c
  have le : T.comap (closed_grade dq) ≤ S := by
    apply max (fun x t h => c x t h)
    intro x t h
    change S.π x t ∈ T x
    rw [(S.π_eq_zero _ _).mpr h]
    exact (T x).zero_mem
  intro x t h
  obtain ⟨u,rfl⟩ := S.epic_π x t
  exact (S.π_eq_zero _ _).mpr (le x h)

private theorem factors {e : I.raw C} (m : e.Monic)
    (d : (I.raw C).Deg 0 e)
    (ess : ∀ T, Clear e T → T ≤ ⊥)
    (a : A.RawZeroD) (b : BaerTest I A)
    {u : A.raw C} (du : (A.raw C).Deg i u) :
    ∃ v : A.raw I, e.comp v = u := by
  let S : A.Sub :=
    .rearm ((closed_grade d).range.comap (closed_grade du))
      (fun x t _ => by rw [a x t]; exact DG.Sub.zero_mem _)
  obtain ⟨w,hw⟩ := m.exists_lift d (u.comp S.ι) (fun _ t => t.2)
  have dw : (S.sub.raw I).Deg i w := by
    apply m.deg₀ d
    rw [hw]
    exact (raw.deg_comp du S.closed_ι.deg).cast (add_zero _)
  obtain ⟨v,dv,hv⟩ := b.extend_deg S dw
  have d' := closed_grade (((raw.deg_comp d dv).cast (zero_add _)).sub du)
  obtain rfl : w = v.comp S.ι := hv.symm
  have c : Clear e d'.range := by
    rintro x t ⟨s,hs⟩
    change e x (v x s) - u x s = e x t at hs
    have h : s ∈ S x := ⟨v x s - t,show e x _ = u x s by rw [map_sub,← hs,sub_sub_cancel]⟩
    have g : e x (v x s) = u x s :=
      congrArg (fun z : S.sub.raw C => z x ⟨s,h⟩) hw
    exact m x (by rw [map_zero,← hs,g,sub_self])
  exact ⟨v,raw.ext' fun x t => sub_eq_zero.mp (ess _ c x ⟨t,rfl⟩)⟩

private theorem onto (P : Box X → Prop) (single : ∀ G, P G → G.RawSingle 0)
    (gen : GermGen P) (ext : ∀ G, P G → BaerTest I G)
    {e : I.raw C} (d : (I.raw C).Deg 0 e) (m : e.Monic)
    (ess : ∀ T, Clear e T → T ≤ ⊥) :
    e.Epic := by
  intro x t
  induction t using DG.induction with
  | deg i t dt =>
    obtain ⟨G,g,u,du,b,rfl⟩ := gen C x i t dt
    obtain ⟨v,rfl⟩ := factors m d ess (single G g).zeroD (ext G g) du
    exact ⟨_,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨s,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := jh
    exact ⟨_,map_add (e x) s t⟩

/-- It suffices to test on generators. -/
theorem of_baer (P : Box X → Prop) (single : ∀ G, P G → G.RawSingle 0)
    (gen : GermGen P) (ext : ∀ G, P G → BaerTest I G) :
    I.Inj := by
  obtain ⟨J,j,C,a,q,d,m,ess⟩ := essential I
  obtain ⟨w,_,l⟩ := (m.bij (onto P single gen ext d m ess)).exists_inv d
  constructor
  intro _ _ _ du mu t
  obtain ⟨s,h⟩ := j.extend du mu (a.comp t)
  exact ⟨(w.comp q).comp s,by
    rw [raw.comp_assoc,h,← raw.comp_assoc,raw.comp_assoc w q a,l, raw.rid_comp]⟩

theorem Inj.test (h : I.Inj) (A : Box X) : BaerTest I A :=
  fun S _ u _ => h.extend S.closed_ι.deg S.monic_ι u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
