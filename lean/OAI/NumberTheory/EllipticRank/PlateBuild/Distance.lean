module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Currency
public import OAI.NumberTheory.EllipticRank.Engine.ModelAPI

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}
attribute [local implicit_reducible] pipes motor

/-- Card presenting a zone in the new HX. -/
abbrev Pass (p : Plate h X) (A : Wire D) := Card (budget p) (port A)

def noteFile (E : Pass p A) : File p := ⟨E.g,E.ok⟩

def noteSig (E : Pass p A) : Sigil p A := ⟨E.x,E.good⟩

/-- Corresponding tight cut: scope of card. -/
def flag (E : Pass p A) := scope (noteFile E) (noteSig E)

@[legal] lemma legal_flag : Legal (@flag D G kx C h X p) := by
  unfold flag noteFile noteSig; legal

lemma tight_flag (E : Pass p A) : p.Tight (flag E) := tight_scope ..

lemma flag_into (E : Pass p A) (i) : flag (E.into i) = flag E :=
  scope_post i (d := 0) (by trop) (noteFile E) (noteSig E)

lemma flag_image (E : Pass p A) (f : Arr A B) :
    flag ((motor p).image E f) = (run h X f).image (flag E) :=
  scope_via (noteFile E) (noteSig E) f

lemma cost_file (g : File p) : (motor p).cost g.val = price g := checkout g

lemma cost_eye (g : File p) (x : Sigil p A) :
    (motor p).cost (g.val ⊔ {see (eye A) 0 x.val}) =
    (motor p).cost g.val + p.length (scope g x) := by
  let c := check (valid_eye p A) (d := 0) (by trop) x
  rw [cost_file]
  exact (cost_file (merge g (unit c))).trans (price_width _ c x rfl)

lemma cost_full (E : Pass p A) :
    (motor p).cost (E.full (eye A)) = (motor p).cost E.g + p.length (flag E) :=
  cost_eye (noteFile E) (noteSig E)

/-- Tight length becomes dimension. -/
lemma dim_zone (E : Pass p A) : ((motor p).zone E).dim = p.length (flag E) := by
  change (motor p).cost (E.full (eye A)) - (motor p).cost E.g = _
  rw [cost_full]; abel

lemma cost_into (E : Pass p A) (i) :
    (motor p).cost (E.into i).g = (motor p).cost E.g := (motor p).inPlug E.ok i

lemma cost_diff (g k : File p) (x y : Sigil p A) {U}
    (i : g.val.On U) (j : k.val.On Uᶜ) (m : x.val.On U) (n : y.val.On Uᶜ) :
    (motor p).cost ((merge g k).val ⊔ {see (eye A) 0 (less x y).val}) =
      (motor p).cost g.val + (motor p).cost k.val + p.length (scope g x ⊔ scope k y) := by
  rw [cost_eye,cost_file,cost_file,cost_file,price_separate i j,scope_separate i j m n]

lemma cross_sep {E F : Pass p A} {U} (i : F.On U) (j : E.On Uᶜ) :
    (motor p).cross (eye A) E F =
    (motor p).cost F.g + (motor p).cost E.g + p.length (flag F ⊔ flag E) := by
  rw [Market.cross,Card.lock,←sup_assoc,sup_comm E.g F.g]
  exact cost_diff (noteFile F) (noteFile E) (noteSig F) (noteSig E) i.1 j.1 i.2 j.2

/-- Card toll reads the directed leakage in tight length. -/
lemma toll (E F : Pass p A) :
    (motor p).toll (eye A) E F = p.length (flag E ⊔ flag F) - p.length (flag F) := by
  rw [Market.toll,
    cross_sep (F.on_into _) ((E.on_into _).mono LR), cost_into,cost_into,
    cost_full,flag_into,flag_into,sup_comm (flag F)]
  abel

/-- So zone inclusion depends only on the flags. -/
lemma zone_le (E F : Pass p A) :
    (motor p).zone E ≤ (motor p).zone F ↔
      p.length (flag E ⊓ flag F) = p.length (flag E) := by
  rw [Motor.zone_le]
  change (motor p).toll (eye A) E F = 0 ↔ _
  rw [toll]
  have e := p.length_modular (tight_flag E) (tight_flag F)
  constructor <;> intro z <;> linarith only [e,z]

lemma zone_mono {E F : Pass p A} (i : flag E ≤ flag F) :
    (motor p).zone E ≤ (motor p).zone F := by rw [zone_le,inf_eq_left.mpr i]

lemma zone_eq {E F : Pass p A} (e : flag E = flag F) :
    (motor p).zone E = (motor p).zone F :=
  le_antisymm (zone_mono e.le) (zone_mono e.ge)

lemma length_inf {U V W : (on h X A).Sub}
    (u : p.Tight U) (v : p.Tight V) (w : p.Tight W)
    (i : p.length (U ⊓ V) = p.length U) (j : p.length (U ⊓ W) = p.length U) :
    p.length (U ⊓ (V ⊓ W)) = p.length U := by
  apply le_antisymm (p.length_mono (p.tight_inf u (p.tight_inf v w)) u inf_le_left)
  have k := inc_inf v (p.tight_inf u w) u inf_le_left
  rw [inf_comm V U,inf_left_comm V U W,i,j] at k
  linarith only [k]

lemma zone_inf {E F K : Pass p A} (e : flag K = flag E ⊓ flag F) :
    (motor p).zone K = (motor p).zone E ⊓ (motor p).zone F := by
  apply le_antisymm (le_inf (zone_mono (e.le.trans inf_le_left))
    (zone_mono (e.le.trans inf_le_right)))
  suffices ∀ Y : (motor p).model.Zone A,
      Y ≤ (motor p).zone E → Y ≤ (motor p).zone F → Y ≤ (motor p).zone K from
    this _ inf_le_left inf_le_right
  intro Y
  obtain ⟨B,rfl⟩ := (motor p).rep_zone Y
  rw [zone_le,zone_le,zone_le,e]
  exact length_inf (tight_flag B) (tight_flag E) (tight_flag F)

end OAI.NumberTheory.EllipticRank.PlateBuild
