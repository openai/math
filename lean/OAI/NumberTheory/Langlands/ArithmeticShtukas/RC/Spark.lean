module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NarrowAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Strip.Quench
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ActionA.Orbit
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Glowing ⇒ soluble via descent and normalization -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

section
variable [Abel N] [Measured N] [Abel M] [Measured M]
  {k : Kit c q.g} {ψ : AF k.p.J R.N} {f : Flame k ψ} {δ : ℝ}

@[expose] def Cue.flick (q : Cue c i U V) {k : Kit c q.g} {ψ : AF k.p.J R.N} (f : Flame k ψ) :
    Program i U V (fun X => ψ k.p.h ⊗ₒ c.wire X) where
  act a := ψ k.p.h ◁ₐ q.x.cast a
  gate := f.γ

namespace Flame

@[expose] def Stable (f : Flame k ψ) (x : Mor (ψ k.p.h) (ψ k.p.h)) : Prop :=
  x ▷ₐ c.wire k.atom.z ≫ₐ turn f.ε = turn f.ε ≫ₐ x ▷ₐ c.wire k.atom.n

omit [Abel N] [Measured N] in
theorem Stable.eps {x : Mor (ψ k.p.h) (ψ k.p.h)} (hx : f.Stable x) :
    c.wire k.atom.z ◁ₐ x ≫ₐ f.ε = f.ε ≫ₐ c.wire k.atom.n ◁ₐ x := by
  unfold Stable at hx
  rw [← turn_turn f.ε, turn]
  have j : c.wire k.atom.z ◁ₐ x ≫ₐ (tBraid ..).hom =
      (tBraid ..).hom ≫ₐ x ▷ₐ c.wire k.atom.z := by strings
  rw [← Mor.seq_assoc,j,Mor.seq_assoc,← Mor.seq_assoc (x ▷ₐ _),hx]
  strings

namespace Fueled
variable (h : f.Fueled δ)


@[expose] def Emits (x : Mor (ψ k.p.h) (ψ k.p.h)) (y : Mor h.ash h.ash) : Prop :=
  f.comb.n ◁ₐ R.nObj.map x ≫ₐ f.comb.q = f.comb.q ≫ₐ (ashInc R).map y

theorem emit {x : Mor (ψ k.p.h) (ψ k.p.h)} (hx : f.Stable x) :
    ∃ y, h.Emits x y := by
  suffices ∃ y, f.comb.q ≫ₐ y = f.comb.n ◁ₐ R.nObj.map x ≫ₐ f.comb.q by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,hy.symm⟩
  apply Present.desc f.comb.presentation
  · have e : f.comb.a ▷ₐ f.comb.H ≫ₐ f.comb.n ◁ₐ R.nObj.map x =
        f.comb.aux ◁ₐ R.nObj.map x ≫ₐ f.comb.a ▷ₐ f.comb.H := by
      dsimp [comb]; strings
    rw [← Mor.seq_assoc,e,Mor.seq_assoc,f.comb.presentation.left,Mor.seq_zero]
  · have e : f.comb.eps ≫ₐ f.comb.n ◁ₐ R.nObj.map x =
        f.comb.z ◁ₐ R.nObj.map x ≫ₐ f.comb.eps := hx.eps.symm
    rw [← Mor.seq_assoc,e,Mor.seq_assoc,f.comb.presentation.right,Mor.seq_zero]


end Fueled
end Flame

omit [Abel N] [Measured N] in
theorem Strip.reflect {D E : Ac.{0}} [Abel D] [Abel E] {F : AF D E} (hf : F.Faithful)
    {ι : Type} [Fintype ι] {s : Strip i U V ι} {w : N → D}
    {a : Program i U V w} {x : ι → Mor (w s.Y) (w s.Y)}
    (h : s.OK (a.post F) (fun j => F.map (x j))) : s.OK a x := by
  refine Ink.Pass.reflect F hf (fun _ _ _ => hf.of_map_isIso) ?_
  have e : s.row (a.post F) (fun j => F.map (x j)) = F.map (s.row a x) := by
    simp [Strip.row,Ink.adjoin_map,Program.post_eval]
  rw [← e]
  exact h

namespace Comb
variable {D : Ac.{0}} [Tensor D] [Abel D] (d : Comb D)

def squeeze (X : D) : Mor (d.n ⊗ₒ (d.H ⊗ₒ X)) (d.Z ⊗ₒ X) :=
  (tAssoc ..).inv ≫ₐ d.q ▷ₐ X

theorem squeeze_map {X Y : D} (f : Mor X Y) :
    d.n ◁ₐ (d.H ◁ₐ f) ≫ₐ d.squeeze Y = d.squeeze X ≫ₐ d.Z ◁ₐ f := by
  unfold squeeze; strings

theorem squeeze_gate {g} (h : d.Pass g) :
    d.n ◁ₐ d.gamma ≫ₐ d.squeeze d.V = d.squeeze d.U ≫ₐ g := by
  unfold squeeze
  rw [Mor.seq_assoc,h.law,mount]
  simp


theorem squeeze_emit {x : Mor d.H d.H} {y : Mor d.Z d.Z}
    (e : d.n ◁ₐ x ≫ₐ d.q = d.q ≫ₐ y) (X : D) :
    d.n ◁ₐ (x ▷ₐ X) ≫ₐ d.squeeze X = d.squeeze X ≫ₐ y ▷ₐ X := by
  have h : d.n ◁ₐ (x ▷ₐ X) ≫ₐ d.squeeze X =
      (tAssoc ..).inv ≫ₐ (d.n ◁ₐ x ≫ₐ d.q) ▷ₐ X := by unfold squeeze; strings
  rw [h,e,squeeze]
  strings

theorem squeeze_epic [TensorRightExact D] (X : D) : (d.squeeze X).Epic :=
  (IsoA.inv_epic _).seq (d.atPresentation X).epic

end Comb

namespace Strip
variable {ι : Type} [Fintype ι]

@[expose] def Glows (s : Strip i U V ι) (f : Flame k ψ) (x : ι → Mor (ψ k.p.h) (ψ k.p.h)) : Prop :=
  s.OK (q.flick f) (fun j => x j ▷ₐ c.wire s.Y)

omit [R.NeutralTensor] in
private theorem ash_iso (Z : Ash R) (b : Mor (ashInc R Z) (ashInc R Z)) (e : b.Epic) : b.IsIso :=
  Mor.Monic.isIso ((monic_iff_epic_of_deg_eq b rfl).2 e) e


theorem Glows.lit {s : Strip i U V ι} {x} (l : s.Glows f x)
    {h : f.Fueled δ} {y : ι → Mor h.ash h.ash} (hy : ∀ j, h.Emits (x j) (y j)) :
    s.Lit q h.gate y := by
  apply Strip.reflect (F := ashInc R) (by intro _ _ _ _ e; exact e)
  have w := Strip.OK.post l (R.nObj.seq (tLeft f.comb.n))
  refine Strip.OK.onto (fun X => f.comb.squeeze (c.coh X)) ?_ ?_ ?_ w ?_ ?_
  · exact fun a => f.comb.squeeze_map (q.coh a)
  · exact f.comb.squeeze_gate h.pass
  · exact fun j => f.comb.squeeze_emit (x := R.nObj.map (x j))
      (y := (ashInc R).map (y j)) (hy j) _
  · exact f.comb.squeeze_epic _
  · exact ash_iso (pad h.ash (c.coh s.Y))

end Strip
end

section
variable {A D : Ac.{0}} [Abel D] [Measured D] {S : BiAF D A D}
    {ι : Type} [Fintype ι] {X : D} {x : ι → Mor X X} {Y : A} {ink : Ink ι Y}

theorem amplify_near {ε : ℝ} (h : ink.Near S x ε)
    {F : AF D D} {r : ℝ} (hr : 0 ≤ r) (sc : F.Scales r)
    (e : IsoA (F (S X Y)) (S (F X) Y))
    (he : ∀ f : Mor X X, ∀ g : Mor Y Y,
      F.map (S.map f g) ≫ₐ e.hom = e.hom ≫ₐ S.map (F.map f) g) :
    ink.Near S (fun j => F.map (x j)) (r * ε) := by
  have key (a b) (hab : F.map a ≫ₐ e.hom = e.hom ≫ₐ b) :
      (len D).rk b = r * (len D).rk a := by
    rw [← (len D).rk_epic_seq e.hom_epic,← hab,(len D).rk_seq_monic _ e.hom_monic,sc.rk_mul]
  have ev (ys : Option ι → Mor Y Y) :
      (len D).rk (Ink.eval S (fun j => F.map (x j)) ys) = r * (len D).rk (Ink.eval S x ys) := by
    apply key
    unfold Ink.eval
    simp only [Ink.adjoin_map, AF.map_sum, Mor.sum_seq, Mor.seq_sum, he]
  have e0 := key (ink.E S X) (ink.E S (F X)) (by simpa [Ink.E] using he (aid X) ink.e)
  constructor
  · rw [Ink.B,e0,ev,← mul_sub, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left h.1 hr

  · rw [Ink.D,ev,← (len D).iso e,sc.len_mul,← mul_sub, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left h.2 hr

end

namespace Cue

variable [Abel N] [Measured N] [Abel M] [Measured M]
  {ι κ : Type} [Fintype ι]

@[expose] def Sparks (q : Cue c i U V) (L : κ → Strip i U V ι) (δ : ℝ) : Prop :=
  ∃ (k : Kit c q.g) (ψ : AF k.p.J R.N) (f : Flame k ψ)
    (x : ι → Mor (ψ k.p.h) (ψ k.p.h)), f.Fueled δ ∧ (∀ j, f.Stable (x j)) ∧ ∀ t, (L t).Glows f x

variable {L : κ → Strip i U V ι} {ink : ∀ t, Ink ι (c.rat (L t).Y)}
    (s : (Map.id R).Spec) (sc : c.wire.Scales 1)
    (read : ∀ t, (L t).Reads q.prog (ink t)) [AllLengths R.N]
include sc read


theorem Sparks.near {δ : ℝ} (h : q.Sparks L δ) :
    ∃ (z : Ash R) (y : ι → Mor z z), len _ z = 1 ∧
      Sheltered ((Map.id R).disjIncl z) ∧
      ∀ t, (ink t).Near s.ratAct.toBiAF y ((L t).cost * δ) := by
  obtain ⟨k,ψ,f,x,hf,stable,glow⟩ := h
  choose y hy using fun j => hf.emit (stable j)
  have pos := inv_pos.mpr hf.pos
  obtain ⟨W₀, hw₀⟩ := AllLengths.exists_len (C := R.N) _ pos.le
  let W := R.η (R.nObj W₀)
  have hw : len _ W = f.d⁻¹ := ((len _).iso (R.nGenericIso.app W₀)).trans hw₀
  have scale : (s.act.right W).Scales f.d⁻¹ := hw ▸ s.measured.right_scales W
  refine ⟨(s.act.right W) hf.ash, fun j => (s.act.right W).map (y j), ?_, ?_, fun t => ?_⟩
  · rw [scale.len_mul,ash_len]
    exact inv_mul_cancel₀ hf.pos.ne'
  · let e : IsoA ((Map.id R).disjIncl ((s.act.right W) hf.ash)) (f.Z ⊗ₒ R.nObj W₀) :=
      s.tensor hf.ash (R.nObj W₀)
    exact ⟨c.wire k.atom.n ⊗ₒ (ψ k.p.h ⊗ₒ W₀), _,
      (f.comb.squeeze_epic (R.nObj W₀)).seq e.inv_epic⟩
  · have debt := hf.debt s sc
    have n := ((glow t).lit hy).near s debt (read t)
    have e : (L t).cost * δ = f.d⁻¹ * ((L t).cost * (δ * f.d)) := by
      rw [← mul_assoc (L t).cost, mul_comm _ f.d, ← mul_assoc,
          inv_mul_cancel₀ hf.pos.ne',one_mul]
    rw [e]
    exact amplify_near n pos.le scale (s.act.swap _ _ W)
      (fun a b => s.act.swap_nat a (R.ratClass.gen.map b) (aid W))


end Cue

theorem small_error {κ : Type} [Finite κ] (cost : κ → ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, cost t * δ ≤ ε := by
  obtain ⟨C,h⟩ := (Set.finite_range cost).bddAbove
  have hc : 0 < max C 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨ε / max C 1, div_pos pos hc, fun t => ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hc,mul_comm (cost t)]
  exact mul_le_mul_of_nonneg_left ((h (Set.mem_range_self t)).trans (le_max_left ..)) pos.le

namespace Cue

open CategoryTheory.Langlands

theorem soluble [Abel N] [Measured N] [Abel M] [Measured M] [AllLengths R.N]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : κ → Strip i U V ι} {ink : ∀ t, Ink ι (c.rat (L t).Y)}
    (s : (Map.id R).Spec) (spec : ReflectsHere s)
    (sc : c.wire.Scales 1) (read : ∀ t, (L t).Reads q.prog (ink t))
    (spark : ∀ δ, 0 < δ → q.Sparks L δ) :
    Ink.Soluble (tensorBi R.RatCat) ink := by
  apply spec
  intro ε pos
  obtain ⟨δ,hδ,cheap⟩ := small_error (fun t => (L t).cost) pos
  obtain ⟨z,y,mass,sheltered,near⟩ := (spark δ hδ).near s sc read
  exact ⟨z,y,mass,sheltered,fun t => (near t).mono (cheap t)⟩

end Cue
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
