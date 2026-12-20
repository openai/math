module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Construct
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Pass
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

/-!
# Functorial properties of sections
-/

namespace OAI.NumberTheory.BSD.RADCOM.C08
open Sheet OAI.NumberTheory.HeckeWeil.AR Kernel
open Construct (sections)

variable [CoreTheory] [TensorPressureTheory]

section
variable {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
  {R : Rotor W G} [R.Law] [R.HasTapes]
  {T S : Kernel W G} {A B : W.C.Ob} {X Y U : W.G.Cut} {f : W.G.Arr}

local notation "e[" A "]" => Ob.full (W.η.ob A)
local notation "test(" T ", " A ", " X ", " P ", " y ")" =>
  W.cyl (Kernel.obj T) A (Kernel.ker T P) (R.action.tr A X y)

private lemma Γpass (hT : T.Input R) (hX : R.action.Core A X) :
    T.Pass R A X (T.Γ R A X) :=
  ((sections R).le_Γ_iff hT hX).mp le_rfl

private lemma leak (hT : T.Input R) (hX : R.action.Core A X)
    {c : ℝ} (hc : 0 ≤ c) {r : ℝ} (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      gap (T.Γ R A X) test(T,A,X,P,y) * c ≤ r * P.mass * ε := by
  have p := hT.ρ_pos
  have pos : 0 < T.ρ * (c + 1) := by positivity
  obtain ⟨δ,d,l⟩ := (Γpass hT hX).leak (r * ε / (T.ρ * (c+1))) (by positivity)
  refine ⟨δ,d,fun P y t => ?_⟩
  linear_combination
    (c+1) * l t + gap_nonneg (T.Γ R A X) test(T,A,X,P,y) +
    P.mass * div_mul_cancel₀ (r * ε) pos.ne'

private lemma map_bound (hT : T.Input R) (hX : R.action.Core A X)
    (hS : S.Input R) (hY : R.action.Core B Y)
    (hf : f :ₒ W.η.ob (T.obj * A) ⟶ W.η.ob (S.obj * B)) {δ : ℝ} (hδ : 0 < δ)
    (e : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      test(T,A,X,P,y) ≤ f.comap test(S,B,Y,P,y)) :
    f.map (T.Γ R A X) ≤ S.Γ R B Y := by
  refine ((sections R).le_Γ_iff hS hY).mpr ⟨?_,fun ε hε => ?_⟩
  · rw [← hf.tgt]
    exact f.map_le_full _
  obtain ⟨δ',d,l⟩ := leak hT hX zero_le_one hS.ρ_pos ε hε
  refine ⟨min δ δ', lt_min hδ d, fun P y t => ?_⟩
  rw [Arr.gap_map _ (by rw [hf.src]; exact (Γpass hT hX).le)]
  apply (gap_anti_right _ (e (t.mono (min_le_left ..)))).trans
  simpa using l (t.mono (min_le_right ..))

private lemma comap_eq (hT : T.Input R) (hX : R.action.Core A X)
    (hS : S.Input R) (hY : R.action.Core B Y)
    (hf : f :ₒ W.η.ob (T.obj * A) ⟶ W.η.ob (S.obj * B)) {δ : ℝ} (hδ : 0 < δ)
    (e : ∀ ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
      test(T,A,X,P,y) = f.comap test(S,B,Y,P,y)) :
    T.Γ R A X = f.comap (S.Γ R B Y) := by
  apply le_antisymm
  · exact (Arr.map_le_iff_le_comap (by rw [hf.src]; exact (Γpass hT hX).le)).mp
      (map_bound hT hX hS hY hf hδ fun _ _ t => (e t).le)
  refine ((sections R).le_Γ_iff hT hX).mpr ⟨?_,fun ε hε => ?_⟩
  · rw [← hf.src]
    exact f.comap_le_full _
  obtain ⟨δ',d,l⟩ := leak hS hY zero_le_one hT.ρ_pos ε hε
  refine ⟨min δ δ', lt_min hδ d, fun P y t => ?_⟩
  rw [e (t.mono (min_le_left ..))]
  apply (f.gap_comap_le ..).trans
  simpa using l (t.mono (min_le_right ..))

private lemma Γmono (hT : T.Input R) (hX : R.action.Core A X)
    (hY : R.action.Core A Y) (l : X ≤ Y) : T.Γ R A X ≤ T.Γ R A Y := by
  have p := Γpass hT hX
  refine ((sections R).le_Γ_iff hT hY).mpr ⟨p.le,fun ε hε => ?_⟩
  obtain ⟨δ,d,h⟩ := p.leak ε hε
  exact ⟨δ,d,fun P y t => (gap_anti_right _
    (Coh.cyl_mono _ _ le_rfl ((hX.tr_le_tr hY y).mpr l))).trans (h t)⟩

private lemma Γcomap (hT : T.Input R) (hA : W.Neutral A)
    (hY : R.action.Core B Y) (hf : W.Integral A B f) :
    T.Γ R A (f.comap Y) = ((W.η.ob T.obj).id * f).comap (T.Γ R B Y) := by
  refine comap_eq hT (hY.comap hf hA) hT hY ?_ one_pos fun P y _ => ?_
  · rw [W.η.ob_mulT, W.η.ob_mulT]
    exact Arr.On.mul (by wt) hf.on
  rw [hY.tr_comap hf hA, Coh.cyl, Coh.cyl, ← hf.on.src, ← hf.on.tgt,
    Arr.comap_id_mul_cross (hT.ker_le _) (by rw [hf.on.tgt]; exact (hY.tr y).le)]

private lemma Γinf (hT : T.Input R)
    (hX : R.action.Core A X) (hY : R.action.Core A Y) :
    T.Γ R A (X ⊓ Y) = T.Γ R A X ⊓ T.Γ R A Y := by
  have i := hX.inf hY
  refine le_antisymm (le_inf (Γmono hT i hX inf_le_left)
    (Γmono hT i hY inf_le_right)) ?_
  have p := Γpass hT hX
  refine ((sections R).le_Γ_iff hT i).mpr ⟨inf_le_left.trans p.le,fun ε hε => ?_⟩
  obtain ⟨δ,d,h⟩ := p.leak _ (half_pos hε)
  obtain ⟨δ',d',h'⟩ := (Γpass hT hY).leak _ (half_pos hε)
  refine ⟨min δ δ',lt_min d d',fun P y t => ?_⟩
  rw [hX.tr_inf hY, Coh.cyl_inf_right (hT.ker_le _) (hX.tr _).le (hY.tr _).le]
  apply (gap_inf_le ..).trans
  linear_combination h (t.mono (min_le_left ..)) + h' (t.mono (min_le_right ..))

private lemma Γclear (hT : T.Input R) (hX : W.Clear A X) :
    T.Γ R A X = e[T.obj] * X := by
  have c := hX.core R.action
  have l : e[T.obj] * X ≤ T.Γ R A X := by
    refine ((sections R).le_Γ_iff hT c).mpr
      ⟨?_,fun ε hε => ⟨1,one_pos,fun P y _ => ?_⟩⟩
    · rw [W.η.ob_mulT]; exact Cut.mul_le_full le_rfl c.le
    · rw [hX.tr R.action, Coh.cyl, Ob.cross, gap_of_le le_sup_right]
      exact mul_nonneg (mul_nonneg hT.ρ_pos.le P.mass_nonneg) hε.le
  symm
  apply eq_of_len_eq l
  apply le_antisymm (len_mono l)
  rw [(sections R).len_Γ hT c, Cut.len_mul le_rfl c.le,
    show len e[T.obj] = W.r T.obj from rfl, hT.rank, mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.neutral.cap_le_mul X hT.width_nonneg) hT.ρ_pos.le

private lemma Γamp (hT : T.Input R) (hX : R.action.Core A X)
    (hB : W.Neutral B) (b : 0 < W.r B) :
    (T.amplify B).Γ R A X = e[B] * T.Γ R A X := by
  have hS := hT.amplify hB b
  have p := Γpass hT hX
  symm
  refine eq_of_len_eq (((sections R).le_Γ_iff hS hX).mpr (p.amplify B)) ?_
  rw [(sections R).len_Γ hS hX, Cut.len_mul le_rfl p.le, (sections R).len_Γ hT hX,
    ← mul_assoc]
  rfl

private lemma Γmul (hT : T.Input R) (hX : R.action.Core A X) (hB : W.Neutral B) :
    T.Γ R (A * B) (X * e[B]) = T.Γ R A X * e[B] := by
  have p := Γpass hT hX
  have e := hB.core_full R.action
  symm
  apply eq_of_len_eq
  · refine ((sections R).le_Γ_iff hT (hX.mul e)).mpr ⟨?_,fun ε hε => ?_⟩
    · rw [← mul_assoc, W.η.ob_mulT]
      exact Cut.mul_le_full p.le le_rfl
    obtain ⟨δ,d,h⟩ := leak hT hX (Cut.len_nonneg e[B]) hT.ρ_pos ε hε
    refine ⟨δ,d,fun P y t => ?_⟩
    have eq : test(T,A * B,X * e[B],P,y) = test(T,A,X,P,y) * e[B] := by
      rw [hX.tr_mul e, hB.tr_full R.action, Coh.cyl, Coh.cyl, Ob.cross, Ob.cross,
        W.η.ob_mulT, Ob.full_mul, Cut.sup_mul_cut, mul_assoc, mul_assoc]
    rw [eq, Cut.gap_mul_right p.le (Coh.cyl_le (hT.ker_le _) (hX.tr _).le) le_rfl]
    exact h t
  · rw [(sections R).len_Γ hT (hX.mul e), Cut.len_mul p.le le_rfl,
      (sections R).len_Γ hT hX,
      (hX.bundle.facts_mul_full hB.bundle hX.le).cap_neutral hB,
      mul_comm (W.r B), ← mul_assoc]
    rfl

private lemma sectionFun (R : Rotor W G) [R.Law] [R.HasTapes] : R.SectionFun where
  Γ_mono := Γmono
  Γ_inf := Γinf
  Γ_mul_full := Γmul
  Γ_clear := Γclear
  Γ_comap := Γcomap
  Γ_amplify := Γamp
  map_Γ_le hT hX hY hf h := by
    rw [Arr.map_le_iff_le_comap (by
      rw [Arr.src_mul, Ob.src_id, hf.on.src, ← W.η.ob_mulT]
      exact (Γpass hT hX).le), ← Γcomap hT hX.neutral hY hf]
    apply Γmono hT hX (hY.comap hf hX.neutral)
    exact (Arr.map_le_iff_le_comap (by rw [hf.on.src]; exact hX.le)).mp h
  map_kernel_Γ_le hT hS hX hf δ hδ hker := by
    refine map_bound hT hX hS hX ?_ hδ fun P y t => ?_
    · rw [W.η.ob_mulT, W.η.ob_mulT]
      exact hf.mul (by wt)
    rw [Coh.cyl, Coh.cyl, ← hf.tgt,
      Arr.comap_mul_id_cross (by rw [hf.tgt]; exact hS.ker_le _) (hX.tr _).le, hf.src]
    exact Ob.cross_mono _ _
      ((Arr.map_le_iff_le_comap (by rw [hf.src]; exact hT.ker_le _)).mp (hker t)) le_rfl
  Γ_eq_kernel_comap hT hS hX hf δ hδ hker := by
    refine comap_eq hT hX hS hX ?_ hδ fun P y t => ?_
    · rw [W.η.ob_mulT, W.η.ob_mulT]
      exact hf.mul (by wt)
    rw [Coh.cyl, Coh.cyl, ← hf.tgt,
      Arr.comap_mul_id_cross (by rw [hf.tgt]; exact hS.ker_le _) (hX.tr _).le,
      hf.src, hker t]

end

public theorem sectionTheory : SectionTheory where
  capScaling := Construct.capScaling
  scaling := Construct.scaling
  sections := sections
  sectionFun := sectionFun

end OAI.NumberTheory.BSD.RADCOM.C08
