module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Cross.Butterfly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import Mathlib.Tactic.Abel

/-! Stamp-corner pairing in a fabric. No monotonicity witnesses in types of the interface. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open DC Function

open Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (K : Set D) {x a b z : D}

structure Box (x a b z : D) : Prop where
  xa : x ≤ a
  xb : x ≤ b
  az : a ≤ z
  bz : b ≤ z

def Box.cross (g : Box x a b z) :
    Cross (F.slot K x) (F.slot K a) (F.slot K b) (F.slot K z) where
  l := F.up K g.xa
  r := F.up K g.xb
  u := F.up K g.az
  v := F.up K g.bz
  comm _ := by rw [F.up_up, F.up_up]

theorem box (h : x ≤ a) (h' : a ≤ z) : Box x a (z - (a-x)) z := by
  refine ⟨h, ?_, h', sub_le_self z (sub_nonneg.mpr h)⟩
  rw [le_sub_iff_add_le]
  exact (show x+(a-x)=a by abel).le.trans h'

/-- Image of a section in a slot. -/
def res (d : D) : F.W d →ₗ[R] F.slot K d :=
  (F.rf K d).f.comp (Submodule.inclusion (show F.W d ≤ (F.w d).space from inf_le_left))

section
omit [IsOrderedAddMonoid D]
theorem res_cycle (d : D) (y : F.W d) : res F K d y ∈ (F.slot K d).cycles 0 :=
  ((F.rf K d).cycles 0 (F.Wcycles d y)).property

theorem res_inj (d : D) : Injective (res F ∅ d) :=
  (F.rf_empty_bij d).1.comp (Submodule.inclusion_injective _)

theorem res_surj (d : D) (c : F.slot ∅ d) (hc : c ∈ (F.slot ∅ d).cycles 0) :
    ∃ y, res F ∅ d y = c := by
  let h := F.rf_empty_bij d
  let z := ((F.rf ∅ d).inv h).cycles 0 ⟨c, hc⟩
  exact ⟨(F.Wcycles d).symm z, (F.rf ∅ d).f_inv_f h c⟩

end

theorem res_up (le : x ≤ z) (y : F.W x) (y' : F.W z) (hy : (y : F.A) = y') :
    (F.up K le).f (res F K x y) = res F K z y' :=
  congrArg (F.rf K z).f (Subtype.ext hy)

/-- The vertex pairing, relating H¹ at x to sections at z via fee a. -/
def Pairs (x a z : D) (h : (F.slot ∅ x).H 1) (s : F.W z) : Prop :=
  ∃ g : Box x a (z - (a-x)) z, (g.cross F ∅).Butterfly h (res F ∅ z s)

variable {F}
theorem exact_empty
    (crt : F.CRT (a-x) (z-a)) :
    ∀ (g : Box x a (z - (a-x)) z), (g.cross F ∅).Exact := by
  intro g
  let b := z - (a-x)
  have meet : F.w a ⊓ F.w b = F.w x := by
    simpa only [show x+(a-x)=a by abel, show x+(z-a)=b by unfold b; abel] using crt.inf x
  have join : F.w a ⊔ F.w b = F.w z := by
    simpa only [show z-(z-a)=a by abel] using crt.symm.sup z
  constructor
  · constructor
    · intro c hc _
      exact (F.monic_empty crt.left).inj_of g.xa (by abel_nf; rfl) (by rw [map_zero]; exact hc)
    · intro u v e
      obtain ⟨u, rfl⟩ := F.rf_surj ∅ a u
      obtain ⟨v, rfl⟩ := F.rf_surj ∅ b v
      change (F.up _ g.az).f _ = (F.up _ g.bz).f _ at e
      rw [F.up_rf, F.up_rf] at e
      have huv : (u : F.A) = v := congrArg Subtype.val ((F.rf_empty_bij z).1 e)
      have hm : (u : F.A) ∈ (F.w x).space := by
        rw [← meet]
        exact ⟨u.2, huv.symm ▸ v.2⟩
      exact ⟨(F.rf ∅ x).f ⟨u, hm⟩, rfl, congrArg (F.rf ∅ b).f (Subtype.ext huv)⟩
  · intro c
    obtain ⟨⟨c, hc⟩, rfl⟩ := F.rf_surj ∅ z c
    have hh : c ∈ (F.w a).space ⊔ (F.w b).space := by
      rw [← Sub.sup_space, join]
      exact hc
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp hh
    refine ⟨(F.rf ∅ a).f ⟨u, hu⟩, (F.rf ∅ b).f ⟨v, hv⟩, ?_⟩
    change _ = (F.up ∅ g.az).f _ + (F.up ∅ g.bz).f _
    rw [F.up_rf, F.up_rf, ← map_add]
    exact congrArg _ (Subtype.ext e.symm)

variable {h h' : (F.slot ∅ x).H 1} {s s' : F.W z}

theorem Pairs.add (p : Pairs F x a z h s) (p' : Pairs F x a z h' s') :
    Pairs F x a z (h+h') (s+s') := by
  obtain ⟨g, p⟩ := p
  obtain ⟨_, q⟩ := p'
  refine ⟨g, ?_⟩
  rw [map_add]
  exact p.add q

theorem Pairs.smul (p : Pairs F x a z h s) (r : R) :
    Pairs F x a z (r•h) (r•s) := by
  obtain ⟨g, p⟩ := p
  refine ⟨g, ?_⟩
  rw [map_smul]
  exact p.smul _

theorem Pairs.sub (p : Pairs F x a z h s) (p' : Pairs F x a z h' s') :
    Pairs F x a z (h-h') (s-s') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using p.add (p'.smul (-1))

theorem Pairs.unique (p : Pairs F x a z h s) (p' : Pairs F x a z h' s)
    (crt : F.CRT (a-x) (z-a)) : h = h' := by
  obtain ⟨g, p⟩ := p
  obtain ⟨_, q⟩ := p'
  exact (exact_empty crt g).unique p q

theorem Pairs.up (p : Pairs F x a z h s) {x' a' z' : D} (hxa : x' ≤ a') (haz : a' ≤ z')
    (hx : x ≤ x') (ha : a ≤ a') (hb : z - (a-x) ≤ z' - (a'-x')) (hz : z ≤ z') :
    Pairs F x' a' z' ((F.up ∅ hx).H 1 h) (Submodule.inclusion (F.W_mono hz) s) := by
  obtain ⟨g, p⟩ := p
  refine ⟨box hxa haz, ?_⟩
  rw [← res_up F ∅ hz s _ rfl]
  exact p.map _ (F.up ∅ hx) (F.up ∅ ha) (F.up ∅ hb) (F.up ∅ hz)
    (by simp [Box.cross, F.up_up]) (by simp [Box.cross, F.up_up])
    (by simp [Box.cross, F.up_up]) (by simp [Box.cross, F.up_up])

theorem Pairs.detect (p : Pairs F x a z h s)
    (crt : F.CRT (a-x) (z-a)) (pos : F.Pos) (ha : (F.slot ∅ a).Van 0) :
    h = 0 ↔ (s : F.A) ∈ F.W (z - (a-x)) := by
  obtain ⟨g, p⟩ := p
  rw [(exact_empty crt g).deflection p]
  constructor
  · rintro ⟨u, hu, v, hv, e⟩
    have hu0 : u = 0 := congrArg Subtype.val ((pos.slot ∅ a).cycle_zero ha ⟨u, hu⟩)
    rw [hu0, map_zero, zero_add] at e
    obtain ⟨w, rfl⟩ := res_surj F _ v hv
    have : s = Submodule.inclusion (F.W_mono g.bz) w :=
      res_inj F z (e.trans (res_up F ∅ g.bz _ _ rfl))
    rw [this]; exact w.2
  · intro m
    refine ⟨0, Submodule.zero_mem _, res F ∅ _ ⟨s, m⟩, res_cycle .., ?_⟩
    rw [map_zero, zero_add]
    exact (res_up F ∅ g.bz _ _ rfl).symm

theorem Pairs.compare (p : Pairs F x a z h s) {x' z' : D} {h' : (F.slot ∅ x').H 1} {s' : F.W z'}
    (p' : Pairs F x' a z' h' s') (hx : x ≤ x') (hz : z' ≤ z)
    (crt : F.CRT (a-x') (z-a)) (pos : F.Pos) (ha : (F.slot ∅ a).Van 0) :
    (F.up ∅ hx).H 1 h = h' ↔ (s : F.A) - s' ∈ F.W (z - (a-x')) := by
  have xa : x' ≤ a := sub_nonneg.mp crt.left
  have az : a ≤ z := sub_nonneg.mp crt.right
  have m := (p.up xa az hx le_rfl (sub_le_sub_left (sub_le_sub_left hx _) _) le_rfl).sub
    (p'.up xa az le_rfl le_rfl (sub_le_sub_right hz _) hz)
  have id : F.up ∅ (le_refl x') = DC.id _ := Hom.ext_apply (F.up_self ∅ _)
  rw [id, id_H, LinearMap.id_apply] at m
  rw [← sub_eq_zero]
  exact m.detect crt pos ha

structure Light (F : Fabric R D) (x a z : D) : Prop where
  pos : F.Pos
  crt : F.CRT (a-x) (z-a)
  a0 : (F.slot ∅ a).Van 0
  b0 : (F.slot ∅ (z - (a-x))).Van 0
  a1 : (F.slot ∅ a).Van 1
  b1 : (F.slot ∅ (z - (a-x))).Van 1

theorem exists_pair (crt : F.CRT (a-x) (z-a)) (s : F.W z) :
    ∃ h, Pairs F x a z h s := by
  have g := box (sub_nonneg.mp crt.left) (sub_nonneg.mp crt.right)
  obtain ⟨h, p⟩ := (exact_empty crt g).charge _ (res_cycle F ∅ z s)
  exact ⟨h, g, p⟩

namespace Light

variable (k : Light F x a z)

def decode : F.W z →ₗ[R] (F.slot ∅ x).H 1 where
  toFun s := (exists_pair k.crt s).choose
  map_add' _ _ := (exists_pair k.crt _).choose_spec.unique
    ((exists_pair k.crt _).choose_spec.add (exists_pair k.crt _).choose_spec) k.crt
  map_smul' _ _ := (exists_pair k.crt _).choose_spec.unique
    ((exists_pair k.crt _).choose_spec.smul _) k.crt

theorem decode_spec (s : F.W z) : Pairs F x a z (k.decode s) s :=
  (exists_pair k.crt _).choose_spec

theorem bijective : Bijective k.decode := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s e
    have m := ((k.decode_spec s).detect k.crt k.pos k.a0).mp e
    let b := z - (a-x)
    have : (⟨s.1, m⟩ : F.W b) = 0 := by
      apply res_inj F b
      rw [map_zero]
      exact congrArg Subtype.val
        ((k.pos.slot ∅ b).cycle_zero k.b0 ⟨_, res_cycle F ∅ b ⟨_, m⟩⟩)
    have e' := congrArg Subtype.val this
    exact Subtype.ext e'
  · intro h
    have g := box (sub_nonneg.mp k.crt.left) (sub_nonneg.mp k.crt.right)
    obtain ⟨c, t⟩ := (g.cross F ∅).paid k.a1 k.b1 h
    obtain ⟨s, rfl⟩ := res_surj F z c t.cycle
    exact ⟨s, (k.decode_spec s).unique ⟨g, t⟩ k.crt⟩

def code : (F.slot ∅ x).H 1 ≃ₗ[R] F.W z :=
  (LinearEquiv.ofBijective k.decode k.bijective).symm

theorem code_eq : k.code h = s ↔ Pairs F x a z h s := by
  have eq : k.code h = s ↔ h = k.decode s := k.code.eq_symm_apply.symm
  rw [eq]
  exact ⟨fun e => e.symm ▸ k.decode_spec s, fun p => p.unique (k.decode_spec s) k.crt⟩

theorem code_spec (h) : Pairs F x a z h (k.code h) := k.code_eq.mp rfl

end Light
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
