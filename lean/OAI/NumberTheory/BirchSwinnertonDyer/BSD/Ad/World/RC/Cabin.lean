module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC.Restore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-! Mixed register and cooling direction for recentering. Attach a finite-bottom
template to the difference `X − Y` of the old and active labels. The cooling ray
lowers the temperature of the old register (Ad H.2). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC

open CAT

section
variable {S : World} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-! The finite-bottom system in rooms -/

def now (x : S.Flight X) : S.Room X := ⟨x.val⟩

@[simp] theorem now_zero : now (0 : S.Flight X) = 0 := rfl

@[simp] theorem now_ten (x : S.Flight X) (y : S.Flight Y) : now (x ⊗ₛ y) = now x ⊗ₛ now y :=
  Room.ext (by simp [now])

@[simp] theorem now_perm (e : X ≃ Y) (x : S.Flight X) : now (e ◂ₛ x) = e ◂ₛ now x :=
  Room.ext (by simp [now])

@[simp] theorem edist_now (x y : S.Flight X) : edist (now x) (now y) = edist x y := rfl

def enterNow (x : S.Flight X) : (0 : S.Room X).Site := x

@[simp] theorem pic_enterNow (x : S.Flight X) : pic (enterNow x) = now x := rfl
@[simp] theorem dist_enterNow (x y : S.Flight X) : dist (enterNow x) (enterNow y) = dist x y := rfl

theorem space_breeze (t : ℝ) :
    (now (S.breeze X t)).space = S.bare (fun _ => S.a.ghz _ 0 (S.k*t)) := by
  rw [breeze_eq]
  rfl

theorem taps_now (S : World) (X : Type) [Finite X] [Nonempty X]
    {s t : ℝ} (ht : 0 ≤ t) (h : t ≤ s) : (now (S.breeze X s)).Taps t :=
  ⟨_, space_breeze _, Filter.Eventually.of_forall fun _ =>
    (Core.Taps.ghz (S.rated_fullReg X) (mul_nonneg S.k_pos.le (ht.trans h))).sub le_rfl
      (mul_nonneg S.k_pos.le ht) (mul_le_mul_of_nonneg_left h S.k_pos.le)⟩

theorem taps_control {t : ℝ} {x : S.Room X} (hx : x.Taps t)
    (e : Equiv.Perm (X × Y)) (he : ∀ p, (e p).1 = p.1) :
    e ◂ₛ (x ⊗ₛ now (S.breeze Y t)) = x ⊗ₛ now (S.breeze Y t) :=
  hx.control (space_breeze _) e he

/-- Base for the mixed register. -/
def base (S : World) (X : Type) [Finite X] [Nonempty X] :=
  old (S.beacon X 0) ⊗ₛ (0 : S.Room X)

abbrev Cabin (S : World) (X : Type) [Finite X] [Nonempty X] := (base S X).Site

/-- Old and finite register paired. -/
def both (x : S.Sky X) (y : S.Flight X) : Cabin S X :=
  stack (enterOld x) (enterNow y)

@[simp] theorem pic_both (x : S.Sky X) (y : S.Flight X) :
    pic (both x y) = old x ⊗ₛ now y := pic_stack ..

theorem tensor_both (S : World) (X : Type) [Finite X] [Nonempty X] :
    IsTensor (both (S := S) (X := X)) :=
  ⟨fun x y z w => (tensor_stack _ _).dist_sq (enterOld x) (enterNow y) (enterOld z) (enterNow w)⟩

@[simp] theorem dist_both_left (x : S.Sky X) (y z : S.Flight X) :
    dist (both x y) (both x z) = dist y z :=
  ((tensor_both S X).isometry_right x).dist_eq ..

@[simp] theorem dist_both_right (x y : S.Sky X) (z : S.Flight X) :
    dist (both x z) (both y z) = dist x y :=
  ((tensor_both S X).isometry_left z).dist_eq ..

variable (S X)

/-- Reference state with both tops at t. -/
def topPair (t : ℝ) := both (S.beacon X t) (S.breeze X t)

opaque fanBox :
    {f : Direction (Cabin S X) //
      (S.beacon X).neg.Pairing 0 f (S.beacon X 0) (S.breeze X 0) (topPair S X 0) both} :=
  let h := jointly (tensor_both S X) (S.beacon X).neg 0 (S.beacon X 0) (S.breeze X 0)
  ⟨_, h.choose_spec⟩

/-- Cooling in the old register. -/
def fan : Direction (Cabin S X) := (fanBox S X).val

theorem pairing (t : ℝ) :
    (S.beacon X).neg.Pairing 0 (fan S X) (S.beacon X t) (S.breeze X t) (topPair S X t) both := by
  have h := (fanBox S X).property
  exact ⟨h.dist_sq, fun _ hs => (h.flow _ _ hs).symm⟩

@[simp] theorem speed_sq : (fan S X).speed^2 = Info.bits X := by
  simp [(pairing S X 0).speed_sq, S.speed_beacon_sq X]

theorem flow_beacon (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (S.beacon X).neg.flow (S.beacon X t) s = S.beacon X (t-s) := by
  rw [← Axis.shift_neg _ hs, Axis.shift_apply, add_comm, ← sub_eq_add_neg]

theorem ray (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (fan S X).flow (topPair S X t) s = both (S.beacon X (t-s)) (S.breeze X t) := by
  rw [← (pairing S X t).ray s hs, flow_beacon _ _ _ hs, Direction.zero_flow]

end

def rho (X : Type) [AddCommGroup X] : Equiv.Perm (X × X) where
  toFun p := (p.1,p.1-p.2)
  invFun p := (p.1,p.1-p.2)
  left_inv _ := by simp
  right_inv _ := by simp

variable {S : World} {X : Type} [Finite X] [AddCommGroup X]

theorem rho_anchor (S : World) (X : Type) [Finite X] [AddCommGroup X] {t : ℝ} (ht : 0 ≤ t) :
    rho X ◂ₛ (old (S.beacon X t) ⊗ₛ now (S.breeze X t)) =
      old (S.beacon X t) ⊗ₛ now (S.breeze X t) :=
  taps_control (taps_old S X ht le_rfl) _ (fun _ => rfl)

theorem rho_base (S : World) (X : Type) [Finite X] [AddCommGroup X] :
    rho X ◂ₛ base S X = base S X := by simpa [base] using rho_anchor S X le_rfl

/-- Lift old register with independent auxiliary P=old−finite. -/
def loadTop (t : ℝ) (x : S.Sky X) : Cabin S X :=
  fly (rho X) (rho_base S X) (both x (S.breeze X t))

@[simp] theorem pic_loadTop (t : ℝ) (x : S.Sky X) :
    pic (loadTop t x) = rho X ◂ₛ (old x ⊗ₛ now (S.breeze X t)) := by
  rw [loadTop, pic_fly, pic_both]

@[simp] theorem dist_loadTop (t : ℝ) (x y : S.Sky X) :
    dist (loadTop t x) (loadTop t y) = dist x y := by
  unfold loadTop
  rw [(isometry_fly _ _).dist_eq, dist_both_right]

theorem load_anchor (S : World) (X : Type) [Finite X] [AddCommGroup X]
    {t : ℝ} (ht : 0 ≤ t) : loadTop t (S.beacon X t) = topPair S X t :=
  pic_ext (by rw [pic_loadTop, topPair, pic_both, rho_anchor _ _ ht])

variable {t : ℝ} {x : S.Sky X}

theorem upper (hx : x.Caps 0 t) (f : X → X) :
    shear f ◂ₛ (old (S.beacon X t) ⊗ₛ old x) = old (S.beacon X t) ⊗ₛ old x := by
  rw [← old_ten, ← old_perm]
  exact congrArg old (hx.upper f)

theorem lower (hx : x.Caps 0 t) :
    shear id ◂ₛ (old x ⊗ₛ old (S.beacon X 0)) = old x ⊗ₛ old (S.beacon X 0) := by
  rw [← old_ten, ← old_perm]
  exact congrArg old (hx.lower (fun a : X => Equiv.subRight a))

private theorem charts (S : World) (X : Type) [Finite X] [AddCommGroup X] :
    Charts (pairIndex S (rho X)) (pairIndex S (shearL id).symm) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun i p => ?_⟩
  funext j
  change p.1 j - (p.1 j - p.2 j) = p.2 j
  simp

private theorem dist_lower (hx : x.Caps 0 t) {c : ℝ} (hc : c ≤ t) :
    dist (S.beacon X t ⊗ₛ x) (S.beacon X c ⊗ₛ S.beacon X t) ≤
      dist (loadTop t x) (both (S.beacon X c) (S.breeze X t)) := by
  rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist, ← edist_dist, ← edist_old,
    ← edist_pic,
    old_ten, old_ten, pic_loadTop, pic_both]
  have eq : (shearL id).symm ◂ₛ (old (S.beacon X t) ⊗ₛ old x) =
      rho X ◂ₛ (old x ⊗ₛ old (S.beacon X t)) := by
    rw [← upper hx id]
    dance
    intro p x
    exact Prod.ext (show p + (x-p) = x by abel) rfl
  rw [← Room.edist_perm _ _ (shearL id).symm, eq,
    control_old S hc _ (fun _ => rfl)]
  rw [Room.edist_eq, space_pair, Room.space_ten, Space.edist_perm,
    Room.edist_eq, space_pair, Room.space_ten, Space.edist_perm]
  simp only [space_old_beacon, space_breeze]
  exact restore_edist (charts S X) (S.rated_fullReg X) hx.le hc (old x).space

/-- Busemann for the cooling direction is nonnegative on lifts,
by comparison with restored-bottom distance. -/
theorem bus_nonneg (hx : x.Caps 0 t) :
    0 ≤ (fan S X).bus (topPair S X t) (loadTop t x) := by
  apply (fan S X).bus_nonneg_of_sq _ _ zero_lt_one
  rw [ray _ _ _ zero_le_one, speed_sq, ← load_anchor S X hx.le, dist_loadTop]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ dist_nonneg
    (dist_lower hx (sub_le_self _ zero_le_one)) 2)
  rw [Sky.dist_sq_ten, (S.beacon X).dist_eq, sub_sub_cancel, mul_pow, sq_abs, speed_beacon_sq]
  exact add_comm ..

/-- Lift then cool, to old temperature zero. -/
def cool (t : ℝ) (x : S.Sky X) : Cabin S X :=
  (fan S X).flow (loadTop t x) t

/-! Signed swap. On the joint
register (old,finite),fresh, let G subtract fresh from old;
V adds old to fresh. -/

open Equiv

private def G (X : Type) [AddCommGroup X] : Perm ((X × X) × X) :=
  controlL (fun f => (Equiv.subRight f).prodCongr (Equiv.refl X))

private def V (X : Type) [AddCommGroup X] : Perm ((X × X) × X) :=
  (shear Prod.fst).symm

private def turn (X : Type) : Perm ((X × X) × X) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Insert an identity in a calculation. -/
theorem via {A B : Sort*} {a b : A} {x y : B}
    (h : a = b) (f : A → B) (h₁ : x = f a) (h₂ : f b = y) : x = y :=
  h₁.trans ((congrArg f h).trans h₂)

private theorem both_old (ax : Perm ((X × X) × X)) (r : Perm (X × X))
    (hax : ∀ a y b, ax ((a,y),b) = (((r (a,b)).1,y),(r (a,b)).2))
    (p : S.Room X) :
    let m := old (S.beacon X t)
    ax ◂ₛ (m ⊗ₛ p ⊗ₛ m) = m ⊗ₛ p ⊗ₛ m := by
  intro m
  have hm : r ◂ₛ (m ⊗ₛ m) = m ⊗ₛ m := by unfold m; rw [ten_old, perm_old]
  refine via hm (fun z => turn X ◂ₛ (z ⊗ₛ p)) ?_ ?_
  · dance
    exact hax
  · dance
    intros; rfl

private theorem gfix (hx : x.Caps 0 t) :
    let z := pic (loadTop t x) ⊗ₛ old (S.beacon X t)
    G X ◂ₛ z = z := by
  rw [pic_loadTop]
  dsimp only
  let rod := (rho X).prodCongr (Equiv.refl X)
  -- Insert an upper shear before the lift
  refine via (upper hx (-·)).symm
    (fun z => G X ◂ₛ rod ◂ₛ turn X ◂ₛ
      (prodComm X X ◂ₛ z ⊗ₛ now (S.breeze X t))) ?_ ?_
  · dance
    intros; rfl
  -- Now only P was shifted
  refine via (taps_control (taps_old S X hx.le le_rfl)
    (Y := X) (shear id) (fun _ => rfl))
    (fun z => rod ◂ₛ (prodAssoc X X X).symm ◂ₛ
      (old x ⊗ₛ prodComm X X ◂ₛ z)) ?_ ?_
  · dance
    intro f x p
    change ((x - -f - f, x - -f - p), f) = ((x, x - (p - f)), f)
    rw [show x - -f - f = x by abel, show x - -f - p = x - (p - f) by abel]
  · dance
    intros; rfl

private theorem vfix (hx : x.Caps 0 t) :
    let z := pic (loadTop t x) ⊗ₛ old (S.beacon X 0)
    V X ◂ₛ z = z := by
  rw [pic_loadTop]
  dsimp only
  refine via (lower hx).symm
    (fun z => V X ◂ₛ (rho X).prodCongr (Equiv.refl X) ◂ₛ turn X ◂ₛ
      (z ⊗ₛ now (S.breeze X t))) ?_ ?_
  · dance
    intros; rfl
  · dance
    intro x f p
    exact Prod.ext rfl (sub_add_cancel f x)

private theorem exchange {c : ℝ} (hc : c ≤ t) (p : S.Room X) :
    V X ◂ₛ G X ◂ₛ (old (S.beacon X t) ⊗ₛ p ⊗ₛ old (S.beacon X c)) =
      old (S.beacon X c) ⊗ₛ p ⊗ₛ old (S.beacon X t) := by
  refine via (control_old S hc
    (controlL fun x : X => Equiv.subLeft x) (fun _ => rfl))
    (fun z => turn X ◂ₛ (z ⊗ₛ p)) ?_ ?_
  · dance
    intro x p f
    exact Prod.ext rfl (show f + (x-f) = x by abel)
  · dance
    intros; rfl

private theorem swap_fix (y : S.Room (X × X))
    (hg : G X ◂ₛ (y ⊗ₛ old (S.beacon X t)) = y ⊗ₛ old (S.beacon X t))
    (hv : V X ◂ₛ (y ⊗ₛ old (S.beacon X t)) = y ⊗ₛ old (S.beacon X t)) :
    freshSwap X X ◂ₛ (y ⊗ₛ old (S.beacon X t)) = y ⊗ₛ old (S.beacon X t) := by
  refine Eq.trans (b := G X ◂ₛ V X ◂ₛ G X ◂ₛ
    (y ⊗ₛ Equiv.neg X ◂ₛ old (S.beacon X t))) ?_ (by rw [perm_old, hg, hv, hg])
  dance
  rintro ⟨x,p⟩ f
  change ((f,p),x) = ((x - -f - (-f + (x - -f)),p), -f + (x - -f))
  rw [show -f + (x - -f) = x by abel, show x - -f - x = f by abel]

/-- Busemann vanishing and fresh-swap factorization after cooling. -/
theorem factor (hx : x.Caps 0 t) :
    (fan S X).bus (topPair S X t) (loadTop t x) = 0 ∧
    ∃ y : S.Flight X, cool t x = both (S.beacon X 0) y := by
  let p := base S X ⊗ₛ old (S.beacon X 0)
  have hg : G X ◂ₛ p = p :=
    both_old (G X) (shearL id) (fun _ _ _ => rfl) (0 : S.Room X)
  have hv : V X ◂ₛ p = p :=
    both_old (V X) (shear id).symm (fun _ _ _ => rfl) (0 : S.Room X)
  have hp : IsTensor (fun (z : Cabin S X) (y : S.Sky X) => stack z (enterOld y)) :=
    ⟨fun z y z' y' => (tensor_stack _ _).dist_sq z (enterOld y) z' (enterOld y')⟩
  obtain ⟨h, hg', hv'⟩ := swap hp (E := (S.beacon X).neg) (b := S.beacon X t)
    hx.le (isometry_fly _ hg) (isometry_fly _ hv) (bus_nonneg hx)
    (by
      apply pic_ext
      rw [pic_fly, pic_stack, pic_enterOld]
      exact gfix hx)
    (by
      apply pic_ext
      rw [pic_fly, pic_stack, flow_beacon S X t hx.le, sub_self, pic_enterOld]
      exact vfix hx)
    (by
      intro s hs
      apply pic_ext
      rw [pic_fly, pic_stack, flow_beacon S X t hs, ray S X t hs, pic_both, pic_enterOld]
      exact both_old (G X) (shearL id) (fun _ _ _ => rfl) _)
    (by
      intro s hs
      apply pic_ext
      rw [pic_fly, pic_fly, pic_stack, pic_stack, flow_beacon S X t hs, ray S X t hs,
        topPair, pic_both, pic_both, pic_enterOld, pic_enterOld]
      exact exchange (sub_le_self t hs) _)
  rw [flow_beacon S X t hx.le, sub_self] at hg' hv'
  replace hg' := congrArg pic hg'
  replace hv' := congrArg pic hv'
  rw [pic_fly, pic_stack, pic_enterOld] at hg' hv'
  exact ⟨h, fresh_strip (cool t x) (enterOld (S.beacon X 0)) (swap_fix _ hg' hv')⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RC
