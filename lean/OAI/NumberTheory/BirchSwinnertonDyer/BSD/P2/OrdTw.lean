module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Map

/-!
Ordinary-pole inclusion map on twists, also controlled-family version.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {I J S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable (P : Type*) [AddCommGroup P]

section
variable [PartialOrder P] [HasOrdinary P]

/-- Ordinary pole inclusion on twists. -/
def ordTw : Twist I Pole S →+o Twist I P S :=
  Twist.mapHom (ordinary P) (OrderAddMonoidHom.id S) (fun _ => rfl)

variable (D E : Twist I Pole S)

@[simp] theorem pole_ordTw (i) :
    (ordTw P D).pole i = ordinary P (D.pole i) := rfl

@[simp] theorem seam_ordTw :
    (ordTw P D).seam = D.seam := rfl

@[simp] theorem ordTw_base (r) :
    ordTw P (.base (I := I) (S := S) r) = .base (ordinary P r) :=
  Twist.map_base ..

@[simp] theorem ordTw_unary (i : I) (p) :
    ordTw P (.unary (S := S) i p) = .unary i (ordinary P p) :=
  Twist.map_unary ..

@[simp] theorem ordTw_rectangle (v : I → Pole) :
    ordTw P (.rectangle (S := S) v) = .rectangle (ordinary P ∘ v) :=
  Twist.map_rectangle ..

@[simp] theorem ordTw_pair (i j : I) (s : S) :
    ordTw P (.pair i j s) = .pair i j s :=
  Twist.map_pair _ (OrderAddMonoidHom.id S) (fun _ => rfl) ..

@[simp] theorem ordTw_restrict (f : J → I) :
    ordTw P (D.restrict f) = (ordTw P D).restrict f :=
  Twist.map_restrict ..

@[simp] theorem ordTw_extend (f : I ↪ J) :
    ordTw P (D.extend f) = (ordTw P D).extend f :=
  Twist.map_extend ..

@[simp] theorem ordTw_inflate (r) (f : I ↪ J) :
    ordTw P (D.inflate r f) = (ordTw P D).inflate (ordinary P r) f :=
  Twist.map_inflate ..

@[simp] theorem ordTw_boxplus (r) :
    ordTw P (D.boxplus r E) = (ordTw P D).boxplus (ordinary P r) (ordTw P E) :=
  Twist.map_boxplus ..

@[simp] theorem null_ordTw [Nulls S] :
    (ordTw P D).Null ↔ D.Null := Iff.rfl

end

variable [Lattice P] [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]

section
variable (D E : Twist I Pole S)

@[simp] theorem ordTw_le_ordTw :
    ordTw P D ≤ ordTw P E ↔ D ≤ E := by
  simp [Twist.le_def]

theorem ordTw_injective : Function.Injective (ordTw P (I := I) (S := S)) :=
  fun _ _ h => le_antisymm ((ordTw_le_ordTw ..).mp h.le) ((ordTw_le_ordTw ..).mp h.ge)

@[simp] theorem live_ordTw (r) :
    (ordTw P D).live (ordinary P r) = D.live r := by
  ext
  rw [← not_iff_not]
  simp only [Twist.notMem_live, pole_ordTw, seam_ordTw, (ordinary_injective P).eq_iff]

variable [Mass S ℝ]

@[simp] theorem width_ordTw :
    (ordTw P D).width = D.width := by
  funext i
  unfold Twist.width
  rw [pole_ordTw, seam_ordTw, RefinesPole.mass_ordinary]
  rfl

variable [Apart S] [Nulls S]

@[simp] theorem bigOn_ordTw (s m) :
    (ordTw P D).BigOn s m ↔ D.BigOn s m := by
  simp [Twist.BigOn]

@[simp] theorem wideWith_ordTw (m) :
    (ordTw P D).WideWith m ↔ D.WideWith m :=
  bigOn_ordTw ..

@[simp] theorem wide_ordTw :
    (ordTw P D).Wide ↔ D.Wide :=
  wideWith_ordTw ..

end

variable {ι κ : Type} {u : ι → ℝ} {v : κ → ℝ}

@[simp] theorem ordinaryCtrl_le_ordinaryCtrl (p q : Ctrl u Pole) :
    ordinaryCtrl P p ≤ ordinaryCtrl P q ↔ p ≤ q :=
  forall_congr' fun _ => ordinary_le_ordinary P _ _

theorem ordinaryCtrl_injective : Function.Injective (ordinaryCtrl P (u := u)) :=
  fun _ _ h => le_antisymm ((ordinaryCtrl_le_ordinaryCtrl ..).mp h.le)
    ((ordinaryCtrl_le_ordinaryCtrl ..).mp h.ge)

@[simp] theorem mass_ordinaryCtrl [ControlsMass P] (p : Ctrl u Pole) :
    mass (ordinaryCtrl P p) = mass p :=
  Ctrl.ext (funext fun _ => RefinesPole.mass_ordinary ..)

section

/-- Ordinary pole inclusion (controlled-family) on twists. -/
def ordTwCtrl : Twist I (Ctrl u Pole) S →+o Twist I (Ctrl u P) S :=
  Twist.mapHom (ordinaryCtrl P) (OrderAddMonoidHom.id S) (fun _ => rfl)

variable (D E : Twist I (Ctrl u Pole) S)

@[simp] theorem pole_ordTwCtrl (i) :
    (ordTwCtrl P D).pole i = ordinaryCtrl P (D.pole i) := rfl

@[simp] theorem seam_ordTwCtrl :
    (ordTwCtrl P D).seam = D.seam := rfl

@[simp] theorem ordTwCtrl_base (r) :
    ordTwCtrl (u := u) P (.base (I := I) (S := S) r) = .base (ordinaryCtrl P r) :=
  Twist.map_base ..

@[simp] theorem ordTwCtrl_unary (i : I) (p) :
    ordTwCtrl (u := u) P (.unary (S := S) i p) = .unary i (ordinaryCtrl P p) :=
  Twist.map_unary ..

@[simp] theorem ordTwCtrl_rectangle (v : I → Ctrl u Pole) :
    ordTwCtrl (u := u) P (.rectangle (S := S) v) = .rectangle (ordinaryCtrl P ∘ v) :=
  Twist.map_rectangle ..

@[simp] theorem ordTwCtrl_pair (i j : I) (s : S) :
    ordTwCtrl (u := u) P (.pair i j s) = .pair i j s :=
  Twist.map_pair _ (OrderAddMonoidHom.id S) (fun _ => rfl) ..

@[simp] theorem ordTwCtrl_restrict (f : J → I) :
    ordTwCtrl (u := u) P (D.restrict f) = (ordTwCtrl P D).restrict f :=
  Twist.map_restrict ..

@[simp] theorem ordTwCtrl_extend (f : I ↪ J) :
    ordTwCtrl (u := u) P (D.extend f) = (ordTwCtrl P D).extend f :=
  Twist.map_extend ..

@[simp] theorem ordTwCtrl_inflate (r) (f : I ↪ J) :
    ordTwCtrl (u := u) P (D.inflate r f) = (ordTwCtrl P D).inflate (ordinaryCtrl P r) f :=
  Twist.map_inflate ..

@[simp] theorem ordTwCtrl_boxplus (r) :
    ordTwCtrl (u := u) P (D.boxplus r E) = (ordTwCtrl P D).boxplus (ordinaryCtrl P r) (ordTwCtrl P E) :=
  Twist.map_boxplus ..

@[simp] theorem null_ordTwCtrl [Nulls S] :
    (ordTwCtrl P D).Null ↔ D.Null := Iff.rfl

@[simp] theorem ordTwCtrl_le_ordTwCtrl :
    ordTwCtrl P D ≤ ordTwCtrl P E ↔ D ≤ E := by
  simp [Twist.le_def]

theorem ordTwCtrl_injective : Function.Injective (ordTwCtrl (u := u) P (I := I) (S := S)) :=
  fun _ _ h => le_antisymm ((ordTwCtrl_le_ordTwCtrl ..).mp h.le) ((ordTwCtrl_le_ordTwCtrl ..).mp h.ge)

@[simp] theorem live_ordTwCtrl (r) :
    (ordTwCtrl P D).live (ordinaryCtrl P r) = D.live r := by
  ext
  rw [← not_iff_not]
  simp only [Twist.notMem_live, pole_ordTwCtrl, seam_ordTwCtrl, (ordinaryCtrl_injective P).eq_iff]

variable [ControlsMass P] [Mass S (Ctrl u ℝ)]

@[simp] theorem width_ordTwCtrl :
    (ordTwCtrl P D).width = D.width := by
  funext i
  unfold Twist.width
  rw [pole_ordTwCtrl, seam_ordTwCtrl, mass_ordinaryCtrl]

variable [Apart S] [Nulls S]

@[simp] theorem bigOn_ordTwCtrl (s m) :
    (ordTwCtrl P D).BigOn s m ↔ D.BigOn s m := by
  simp [Twist.BigOn]

@[simp] theorem wideWith_ordTwCtrl (m) :
    (ordTwCtrl P D).WideWith m ↔ D.WideWith m :=
  bigOn_ordTwCtrl ..

@[simp] theorem wide_ordTwCtrl :
    (ordTwCtrl P D).Wide ↔ D.Wide :=
  wideWith_ordTwCtrl ..

end

variable [Controls S] [ControlsFlip S] (D : Twist I (Ctrl u Pole) (Ctrl u S))

@[simp] theorem eval_ordTwCtrl (a : ι) :
    (ordTwCtrl P D).eval a = ordTw P (D.eval a) := rfl

@[simp] theorem ordTwCtrl_const (D : Twist I Pole S) :
    ordTwCtrl P (D.const u) = (ordTw P D).const u := rfl

@[simp] theorem ordTwCtrl_reindex (f : κ → ι) (hf : Bound.Lin v (u ∘ f)) :
    ordTwCtrl P (D.reindex f hf) = (ordTwCtrl P D).reindex f hf := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
