module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Frames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACStock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Move

/-! The atlas as a kit and full correspondence of symmetric laws. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark

open _root_.CategoryTheory CategoryTheory Limits
open P2 (SensorAtlas)
open P2.SensorAtlas Frame
open BSDSpec.Skylark Patterns
open BSDSpec.SAC

attribute [local instance 2000] Preorder.smallCategory
set_option smartUnfolding false

variable (A : SensorAtlas)

@[expose] public section

abbrev AtlasJets := Jets (wire A.J.W)

variable (j : AtlasJets A)

abbrev output := stock A.J.W A.J.standard j

def Aligned : Prop :=
  ∀ {I : Type} [Finite I] (d : I → Pole) x, BSDSpec.SAC.Sensor j d x ↔ A.Sensor (poles ∘ d) x

abbrev paint : BSDSpec.Skylark.Palette where
  Color := A.Hue
  n c := (A.spec c).1
  weight := A.weight
  pos := A.weight_pos
  star := none

abbrev plan {I} (m : (paint A).Plan I) : A.Plan I :=
  ⟨m.blocks, m.axis, m.onto⟩

def kit : Kit (output A j) where
  P := paint A
  S := A.S
  O := A.O
  v := A.v
  put m d := ((plan A m).frame (poles ∘ d)).put

end

variable {A} {I : Type}

lemma poles_arr (D : I → P2.Pole) : ∃ d, poles ∘ d = D := by
  choose d hd using fun i => poles_surjective (D i)
  exact ⟨d, funext hd⟩

abbrev place (m : A.Plan I) : (paint A).Plan I :=
  ⟨m.X, m.pos, m.range⟩

/-- TypeFor at a frame; definitional compatibility. -/
def typed {n} (D : Fin (n+1) → P2.Pole) (x : A.L D) (c : A.Hue) : Prop :=
  ∃ h : n = (A.spec c).1, ∀ r : ℝ,
    ∃ m, ((plan A m).frame D).put x = A.O ∧
      ∀ i, m.axis i = ⟨(c, r), i.cast (congrArg (· + 1) h)⟩

lemma typed_iff {n} (s : A.Spec n) (c : A.Hue) :
    typed s.pole s.eye.val c ↔ s.color = A.palette c := by
  rw [← A.spec_color]
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨m, hx, he⟩ := h 0
    have em : plan A m = A.blockPlan (c, 0) := Plan.ext he
    rw [em] at hx
    exact (test_color _ _ (A.blockPlan (c, 0))).mp (hx.trans (put_token (A := A) (c, 0)).symm)
  · intro h
    have en : n = (A.spec c).1 := congrArg Sigma.fst h
    subst n
    exact ⟨rfl, fun r => ⟨place (A.blockPlan (c, r)),
      ((test_color _ _ (A.blockPlan (c, r))).mpr h).trans (put_token (A := A) (c, r)), fun _ => rfl⟩⟩

lemma typed_unique {n} (s : A.Spec n) : ∃! c, typed s.pole s.eye.val c := by
  obtain ⟨c, hc⟩ := A.palette.surjective s.color
  exact ⟨c, (typed_iff s _).mpr hc.symm, fun d hd => A.palette.injective
    (((typed_iff s _).mp hd).symm.trans hc.symm)⟩

lemma typed_exists (c : A.Hue) :
    ∃ D x, A.Sensor D x ∧ typed (n := (A.spec c).1) D x c :=
  ⟨_, _, (A.spec c).2.eye.sensor, (typed_iff _ c).mpr (A.spec_color c)⟩

lemma typed_star (A : SensorAtlas) :
    typed (A := A) (n := 0) (fun _ => poles (A.b • H)) ⊤ none := by
  rw [map_smul, poles_H]
  exact (typed_iff A.refSpec none).mpr rfl

lemma empty_plan (m : A.Plan Empty) (D : Empty → P2.Pole) :
    (m.frame D).put ⊤ = A.O := by
  obtain rfl : m = A.empty.plan := Plan.ext (fun i => i.elim)
  obtain rfl : D = A.empty.pole := funext fun i => i.elim
  rfl

lemma can_send (m n : A.Plan I) : ∃ g, Sends g m n := by
  obtain ⟨g, -, h⟩ := m.can_send n P2.Colors.room_empty (by simp [P2.Colors.Away])
    (by simp [P2.Colors.Away])
  exact ⟨g, h⟩

variable [Finite I] {j : AtlasJets A}

lemma moves (hj : Aligned A j) (m n : (paint A).Plan I)
    {g} (hg : Sends g (plan A m) (plan A n)) :
    (kit A j).Moves m n (A.action.withBot.iso g) :=
  fun d _ h => congrArg WithBot.some (hg.act_put (poles ∘ d) ((hj d _).mp h))

lemma fits (hj : Aligned A j) (m : A.Plan I)
    (D : I → P2.Pole) (s) (hs : (m.frame D).Has s) :
    (kit A j).Fits (place m) s := by
  obtain ⟨d, rfl⟩ := poles_arr D
  obtain ⟨x, h, rfl⟩ := hs
  exact ⟨d, x, (hj _ _).mpr h, rfl⟩

public theorem mechanics (hj : Aligned A j) : (kit A j).Mechanics A.b where
  all_colors d _ hx hp := typed_unique (A := A) ⟨_, ⟨_, (hj d _).mp hx⟩, hp⟩
  no_more c := by
    obtain ⟨D, x, h, hx⟩ := typed_exists (A := A) c
    obtain ⟨d, rfl⟩ := poles_arr D
    exact ⟨d, x, (hj _ _).mpr h, hx⟩
  star := typed_star A
  all s := by
    obtain ⟨F, h⟩ := exists_put (A := A) s
    exact ⟨_, F.finite, _, fits hj F.plan F.pole s h⟩
  order m d _ _ hx hy := ((plan A m).frame _).put_le ((hj d _).mp hx) ((hj d _).mp hy)
  inf m d _ _ hx hy := ((plan A m).frame _).put_inf ((hj d _).mp hx) ((hj d _).mp hy)
  bot m d := ((plan A m).frame (poles ∘ d)).put_bot
  reference m := empty_plan (plan A m) _
  unit := A.v_O
  volume m d _ hx := ((plan A m).frame _).v_put ((hj d _).mp hx)
  push m d d' h _ hx := (plan A m).put_push (D' := poles ∘ d')
    (fun i => poles_mono (h i)) ((hj d _).mp hx)
  pairing := pairing_nonempty A.J.C
  append m n p e hm hn d f _ _ hx hy :=
    let ⟨h, h'⟩ := append_frames (plan A m) (plan A n) (plan A p) e hm hn (poles ∘ d)
      f ((hj (lhs e d) _).mp hx) ((hj (rhs e d) _).mp hy)
    ⟨(hj d _).mpr h, h'⟩
  shift m n := let ⟨_, h⟩ := can_send _ _; ⟨_, moves hj m n h⟩

/-! ### Symmetry criterion -/

lemma scale_ratio {g} {m n : A.Plan I} (p : Sends g m n) :
    A.action.withBot.scale g = A.mass m.X / A.mass n.X := by
  let F := m.frame (fun _ => A.ref)
  have h : F.Sensor ⊤ := P2.IsSensor.top _
  have hp : 0 < A.v (F.put ⊤) := by
    rw [F.v_put h]
    refine div_pos ?_ (A.mass_pos _)
    let := Fintype.ofFinite F.I
    rw [A.size_top]
    exact Finset.prod_pos fun _ _ => posPart_pos (lt_of_lt_of_eq A.pos A.width_ref.symm)
  apply mul_right_cancel₀ hp.ne'
  change scale g * _ = _
  rw [← v_act]
  exact ratio (F := F) p ⟨_, h, rfl⟩

lemma rename_eq {m n : (paint A).Plan I} {φ ψ} (U : Pattern (kit A j).Reader)
    (hφ : (kit A j).Moves m n φ) (hψ : (kit A j).Moves m n ψ)
    (fits : ∀ s : (kit A j).S, (s : (kit A j).Reader) ∈ U.support → (kit A j).Fits m s) :
    U.rename φ = U.rename ψ := by
  apply U.rename_congr
  intro s hs
  induction s using WithBot.recBotCoe with
  | bot => rw [map_bot, map_bot]
  | coe s =>
    obtain ⟨d, x, hx, rfl⟩ := fits s hs
    exact (hφ d _ hx).trans (hψ d _ hx).symm

variable {d : (kit A j).Prices}

/-- Finite-placement criterion versus group action on the global system. -/
public theorem symLaw (hj : Aligned A j) :
    (kit A j).SymLaw d ↔ A.action.withBot.SymLaw d := by
  constructor
  · intro h
    refine ⟨h.toLaw, fun g U => ?_⟩
    obtain ⟨F, r, p, hf⟩ := sends_cover g _
      (U.finite_support.preimage WithBot.coe_injective.injOn)
    rw [scale_ratio p]
    exact h.scale _ (place F.plan) (place r) U (moves hj _ _ p)
      (fun s hs => fits hj _ _ _ (hf s hs))
  · intro h
    refine ⟨h.toLaw, ?_⟩
    intro I _ φ m n U hφ hU
    obtain ⟨g, p⟩ := can_send (plan A m) (plan A n)
    rw [rename_eq U hφ (moves hj m n p) hU]
    have e := h.dim g U
    rw [scale_ratio p] at e
    exact e

public theorem best (hj : Aligned A j) :
    (kit A j).Best d ↔ A.action.withBot.Best d := by
  constructor
  · intro h
    exact ⟨(symLaw hj).mp h.toSymLaw, fun hf hg =>
      h.best ((symLaw hj).mpr hf) ((symLaw hj).mpr hg)⟩
  · intro h
    exact ⟨(symLaw hj).mpr h.toSymLaw, fun hf hg =>
      h.best ((symLaw hj).mp hf) ((symLaw hj).mp hg)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
