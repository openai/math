module

public import OAI.NumberTheory.Langlands.Palette.Cadence
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.Langlands.Hyper.Cycle.Quasi

/-!
# Internal grade two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper CategoryTheory

namespace Hyper.Free
variable {k : Type} [Field k] {A : Type} {U : Type*} [Ring A] [Algebra k A]
  [AddCommGroup U] [Module k U] (a : Signed k A) (g : Grade k U)

/-- Testing on dual numbers, forgetting gradings. -/
lemma gen_injective (e : A →ₐ[k] k) (he : ∀ ⦃i x⦄, a.Homog i x → i ≠ 0 → e x = 0) :
    Function.Injective (gen a g) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => (Module.forall_dual_apply_eq_zero_iff k v).mp ?_
  intro φ
  let f := (TrivSqZeroExt.inlAlgHom k k k).comp e
  let u := TrivSqZeroExt.inrHom k k ∘ₗ φ
  have h {i x} (hx : Word a g i x) : i ≠ 0 → (subst f u x).fst = 0 := by
    induction hx with
    | left hx => rw [subst_left]; exact he hx
    | right => rw [subst_right]; intro; rfl
    | @mul i j _ _ _ _ hx hy =>
      intro hij
      rw [map_mul, TrivSqZeroExt.fst_mul]
      by_cases hi : i = 0
      · rw [hy (by omega),mul_zero]
      · rw [hx hi,zero_mul]
  have ok : Valid a g f u := by
    intro i j x y hx hy
    rw [mul_comm]
    by_cases hi : i * j = 0
    · rw [hi,sgn_zero,one_smul]
    have : subst f u y * subst f u x = 0 := by
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hi
      ext <;> simp [h hx hi,h hy hj]
    rw [this,smul_zero]
  change (u v).snd = _
  rw [← eval_gen ok,hv,map_zero]
  rfl

variable {a g} {n i : ℤ} {x : Free a g}
  (ha : a.From 0) (hg : g.From 1)
include ha hg

lemma BiWord.upper_two (hx : BiWord a g n i x) (h : x ≠ 0) : i ≤ 2*n := by
  induction hx with
  | @base n _ hx =>
    have : 0 ≤ n := le_of_not_gt fun hn => h (by rw [ha hn hx,map_zero])
    omega
  | @gen n _ hx =>
    have : 1 ≤ n := le_of_not_gt fun hn => h (by rw [hg hn hx,map_zero])
    omega
  | mul _ _ hx hy =>
    have := hx (left_ne_zero_of_mul h)
    have := hy (right_ne_zero_of_mul h)
    omega

variable [CharZero k] (scalar : ∀ x, a.Homog 0 x → ∃ c : k, x = c • (1 : A))
include scalar

omit ha hg in
lemma BiWord.zero_zero (hx : BiWord a g 0 0 x) : ∃ c : k, x = c • (1 : Free a g) := by
  obtain ⟨c,hc⟩ := scalar _ ((aug a g).homog hx.homog)
  exact ⟨c, by rw [← hx.base_aug rfl,hc,map_smul,map_one]⟩

lemma BiWord.one_two (hx : BiWord a g n i x) (hn : n = 1) (hi : i = 2) :
    ∃ v, g.Homog 1 v ∧ Free.gen a g v = x := by
  induction hx with
  | base => omega
  | gen hx => exact ⟨_, hn ▸ hx, rfl⟩
  | @mul n i m j x y hx hy ih jh =>
    by_cases h : x * y = 0
    · exact ⟨0,g.homog_zero _, by rw [h,map_zero]⟩
    have := hx.le
    have := hy.le
    have := hx.upper_two ha hg (left_ne_zero_of_mul h)
    have := hy.upper_two ha hg (right_ne_zero_of_mul h)
    by_cases e : n = 0
    · have : i = 0 := by omega
      subst n i
      obtain ⟨c,rfl⟩ := hx.zero_zero scalar
      obtain ⟨v,hv,rfl⟩ := jh (by omega) (by omega)
      exact ⟨c • v, hv.smul c, by rw [smul_mul_assoc,one_mul,map_smul]⟩
    · have : m = 0 := by omega
      have : j = 0 := by omega
      subst m j
      obtain ⟨c,rfl⟩ := hy.zero_zero scalar
      obtain ⟨v,hv,rfl⟩ := ih (by omega) (by omega)
      exact ⟨c • v, hv.smul c, by rw [mul_smul_comm,mul_one,map_smul]⟩

lemma internal_two (r : Attach a.dga g) {x} (hx : r.internal.Homog 2 x) :
    ∃ y v, a.Homog 2 y ∧ g.Homog 1 v ∧ x = base a g y + gen a g v := by
  refine r.of_internal hx (fun x => ∃ y v, a.Homog 2 y ∧ g.Homog 1 v ∧
    x = base a g y + gen a g v) ?_ ?_
  · intro n x h
    by_cases hz : x = 0
    · exact ⟨0,0,a.homog_zero _,g.homog_zero _,by simp [hz]⟩
    have := h.le
    have := h.upper_two ha hg hz
    by_cases e : n = 2
    · subst n
      exact ⟨_,0, (aug a g).homog h.homog,g.homog_zero _,
        by rw [h.base_aug rfl,map_zero,add_zero]⟩
    · obtain ⟨v,hv,hv'⟩ := h.one_two ha hg scalar (by omega) rfl
      exact ⟨0,v,a.homog_zero _,hv, by rw [map_zero,zero_add,hv']⟩
  · rintro _ _ ⟨y,v,hy,hv,rfl⟩ ⟨z,w,hz,hw,rfl⟩
    exact ⟨_,_,hy.add hz,hv.add hw,by rw [map_add,map_add,add_add_add_comm]⟩

end Hyper.Free

namespace Palette
variable {A : Arena} {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  (P : Palette A L) (T : Trial ℂ C L) (a : Arena.Augmentation A) {X : C}

def untie (X) : P.family.packets T X →ₗ[ℂ] P.tie T X :=
  ((A.probe a.L).toLinearMap.comp (P.family.label T) |>.prod
    ((P.family.valF T).flip a.L)).codRestrict _ (fun x => P.family.lift T x a.L)

lemma untie_tied (z : P.tie T X) :
    P.untie T a X (P.tied T X z) = z := by
  refine Subtype.ext (Prod.ext (a.probe_simple _) ?_)
  change a.L 1 • z.val.2 = _
  rw [a.one,one_smul]

lemma tied_untie {x} (hx : (P.family.packetGr T X).Homog 1 x) :
    P.tied T X (P.untie T a X x) = x := by
  obtain ⟨hl,hv⟩ := (P.family.packet_homog T).mp hx
  have h : A.gradQ.Homog 0 (P.family.label T x) := A.label_homog.mp hl
  refine P.family.packets_ext T ((a.simple_probe _).trans h.proj_self) (fun φ => ?_)
  rw [P.val_tied]
  induction φ using A.testGr.induction with
  | add _ _ hx hy => rw [map_add]; exact (add_smul ..).trans (congrArg₂ _ hx hy)
  | homog i φ hφ =>
    by_cases hi : i = 1
    · subst i
      have hd : A.gr.dual.Homog 0 φ := A.test_homog.mp hφ
      have e : φ 1 • a.L = φ := by
        ext y
        rw [← A.gr.dual_apply_proj hd y,← a.const y,map_smul]
        exact mul_comm ..
      change φ 1 • P.family.valF T x a.L = _
      rw [← map_smul,e]
    · have hz : φ 1 = 0 := P.slot.single.kill hφ hi
      rw [hv.kill hφ hi,hz,zero_smul]

include a

lemma gen_injective (X) : Function.Injective (P.gen T X) := by
  unfold gen stage
  rw [Family.Slot.stage_eq]
  exact Free.gen_injective _ _
    (AlgHom.ofLinearMap a.L.toLinearMap a.one a.mul) (fun _ _ => a.kill)

private lemma internal_two (X) :
    ∀ x, ((P.stage T).internal.gr X).Homog 2 x →
      ∃ y v, A.gr.Homog 2 y ∧ (P.family.packetGr T X).Homog 1 v ∧
        x = (P.stage T).sections.app X y + P.gen T X v := by
  unfold gen stage
  rw [Family.Slot.stage_eq]
  exact fun _ => Free.internal_two (a := A.signed) A.gr.from_zero (P.generators_from T X)
    (fun y hy => ⟨_,((a.const y).trans (CGrade.Homog.proj_self hy)).symm⟩)
    ((P.family.ext T A.relation).tower.rel X)

lemma grade_two {x} (hx : ((P.stage T).internal.gr X).Homog 2 x) :
    ∃ y : A.gr.piece 2, ∃ z, x = (P.stage T).sections.app X y.val + P.knot T X z := by
  obtain ⟨y,v,hy,hv,rfl⟩ := P.internal_two T a X x hx
  exact ⟨⟨y,hy⟩,_,congrArg (fun v => _ + P.gen T X v) (P.tied_untie T a hv).symm⟩

lemma knot_injective (X) : Function.Injective (P.knot T X) :=
  (P.gen_injective T a X).comp (Function.LeftInverse.injective (P.untie_tied T a))

local notation "S" => P.stage T

lemma entry_injective (g : T.Good J) (X) :
    Function.Injective ((S).entry.app X) := by
  intro x y e
  rw [P.entry_gen,P.entry_gen] at e
  have eq := congrArg (fun z => P.family.valF T z a.L) (P.gen_injective T a X e)
  change a.L 1 • T.i.app X x = a.L 1 • T.i.app X y at eq
  rw [a.one,one_smul,one_smul] at eq
  exact g.inj X eq

omit a

lemma homog_tied (X z) : (P.family.packetGr T X).Homog 1 (P.tied T X z) :=
  P.slot.homog_make T _ _ _ (A.label_homog.mpr (A.simpleQ_homog z.val.1))

lemma internal_knot (X z) :
    ((S).internal.gr X).Homog 2 (P.knot T X z) :=
  P.slot.internal_gen T _ _ (P.homog_tied T X z)

private lemma d_two (X y z) : ((S).V.str X).d ((S).sections.app X y + P.knot T X z) =
    -(S).sections.app X z.val.1.val := by
  rw [map_add,P.d_knot,DGA.Hom.commute]
  change (S).sections.app X 0 + _ = _
  rw [map_zero,zero_add]

def entryTwo : Hyper.Cycle (T.A.single 0) ((S).internal.piece 2).coeff 1 :=
  ((S).internal.piece 2).lift _ (P.internal_entry T)

variable (g : T.Good J)
include a g

private lemma quasi : (P.entryTwo T).Quasi J where
  mono {X} x v _ hd := by
    obtain ⟨y,z,hv⟩ := P.grade_two T a v.prop
    have e : (S).entry.app X x = ((S).V.str X).d v.val := congrArg Subtype.val hd
    rw [hv,P.d_two] at e
    have h₁ := ((S).entry.degree X).homog (T.A.homog_single 0 x)
    have h₂ : ((S).V.str X).Homog 2 ((S).entry.app X x) := by
      rw [e]; exact neg_mem (show (S).sections.app X z.val.1.val ∈ ((S).V.str X).piece 2
        from ((S).sections.app X).homog z.val.1.prop)
    have hx : x = 0 := P.entry_injective T a g X ((h₁.zero_of_ne h₂ (by decide)).trans (map_zero _).symm)
    exact Loc.all (fun _ _ => ⟨0,by rw [map_zero,hx,map_zero]⟩)
  epi {X} v hd := by
    obtain ⟨y,z,hv⟩ := P.grade_two T a v.prop
    have e : ((S).V.str X).d v.val = 0 := congrArg Subtype.val hd
    rw [hv,P.d_two,neg_eq_zero] at e
    have hz : z.val.1 = 0 := Subtype.ext (P.sec_injective T X (e.trans (map_zero _).symm))
    have over : T.p X z.val.2 = 0 := z.prop.trans (by rw [hz,map_zero])
    obtain ⟨x,hx⟩ := g.exact over
    rw [P.ker_knot T X z x hz hx.symm] at hv
    refine (g.surj X (P.σ y)).mono ?_
    rintro Y u ⟨m,hm⟩
    let z' : P.tie T Y := ⟨(y,m),hm⟩
    refine ⟨(T.A.single 0).res u x, ⟨_,P.internal_knot T Y z'⟩,rfl,Subtype.ext ?_⟩
    change (S).entry.app Y ((T.A.single 0).res u x) - ((S).V.str Y).d (P.knot T Y z') =
      (S).V.coeff.res u v.val
    rw [P.d_knot, sub_neg_eq_add,hv,map_add,(S).entry.natural,add_comm]
    exact congrArg (· + _) ((S).sections.natural u y.val).symm

variable {D : Sys ℂ C}

lemma entryTwo_bijective :
    Function.Bijective (H.post (J := J) (L := D) (P.entryTwo T)) :=
  (P.quasi T a g).bijective

lemma entry_post_injective :
    Function.Injective (H.post (J := J) (L := D) (S).entry) :=
  fun _ _ e => (P.entryTwo_bijective T a g).1 ((S).internal.injective_incl 2 (by
    rw [H.post_post,H.post_post]; exact e))

/-- Diagonal in grade two is extension classes. -/
theorem diagonal_two (x : H J D (S).V.coeff) :
    ((S).internal.toInternal.Diag x ∧ (H.gr _ _ _).Homog 2 x) ↔
      ∃ y, (H.gr J D _).Homog 1 y ∧ H.post (S).entry y = x := by
  rw [Internal.diag_piece_iff]
  have e (y : H J D (T.A.single 0)) :
      H.post ((S).internal.piece 2).incl (H.post (P.entryTwo T) y) =
        H.post (S).entry y := H.post_post ..
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨y,rfl⟩ := (P.entryTwo_bijective T a g).2 z
    refine ⟨_,(H.gr J D _).homog_proj 1 y,?_⟩
    rw [← e, ← (H.degree_post _).proj]
    exact congrArg _ hz.proj_self
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,(H.degree_post _).homog hy, e y⟩

end Palette
end OAI.NumberTheory.Langlands
