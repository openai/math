module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinWind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record

/-!
# Promoting local Sat formulas to global moves: certificates

In namespace `WX.Pose.Lays`.

* `Sail` witness: given payment relation, a Wide motion, and a nominal
  Sat between spoke slots.
* `sailE`: advance to actual grade and apply between sections.
* The witness certifies `OnE`: the motion allows, and in the layout
  `sailE` presents its formula on high sections.
  This for all pairs of caps with payment (`W.Pays`).

We also define `sailR`, the mark slot map (advance then snip).
In `SailBand` we prove this gives the band map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory WireBox.Records

variable {C : Context} {W : WX C}
variable {X Y : W.α → Ribbon} {p q : W.Pose}
variable (hx : p.Lays X) (hy : q.Lays Y)

abbrev Moves (X Y : W.α → Ribbon) :=
  ∀ i, (X i).wide C ⟶ (Y i).wide C

abbrev OnE (a b) (m : Moves X Y) :=
  hx.records.OnE hy.records a b m

abbrev LocalMoves (X Y : W.α → Ribbon) (v : W.Plc) :=
  ∀ i, ((X i).wide C).band (v i) ⟶ ((Y i).wide C).band (v i)

abbrev OnB (v k l k' l') (m : LocalMoves X Y v) :=
  hx.records.OnB hy.records v k l k' l' m

variable {d : W.T} (f : Sat hx.sys hy.sys d)

abbrev sailE (a b) :
    (Γ hx.sys).obj (hx.top a) ⟶ (Γ hy.sys).obj (hy.top b) :=
  (f.advance (hx.gain hy a b)).Γ.app (hx.top a) (hy.top b) (hx.gain_exact hy a b)

abbrev sysR (hx : p.Lays X) (v : W.Plc) (t) := QSlot hx.sys [W.pin p.root v t]

abbrev sailR (v a b t u) :
    (Γ (hx.sysR v t)).obj (hx.top a) ⟶ (Γ (hy.sysR v u)).obj (hy.top b) :=
  ((f.advance (hx.gain hy a b)).snip (W.pin p.root v t) (W.pin q.root v u)).Γ.app
    (hx.top a) (hy.top b) (hx.gain_exact hy a b)

/-- Certificate with payment relation r. -/
structure Sail (r : W.α → Ration) (m : Moves X Y)
    (f : Sat hx.sys hy.sys d) : Prop where
  funded : W.Funded r
  paid {a b} : W.Pays r a b → hx.Paid hy d a b
  onE {a b} : W.Pays r a b → hx.OnE hy a b m (hx.sailE hy f a b)

variable {hx hy} {f : Sat hx.sys hy.sys d}
variable {r : W.α → Ration} {m : Moves X Y}
variable {a b a' b' : W.Cap} {v : W.Plc} {t u : W.Depth}
variable (c : hx.Paid hy d a b)

lemma sailE_eq (le : hx.top a + d ≤ hy.top b) (c : hx.Paid hy d a b) :
    hx.sailE hy f a b = f.Γ.app _ _ le :=
  (c.agrees f).map (sections ..) _ _ (hx.gain_exact hy a b) le

lemma top_mono (hx : p.Lays X) : Monotone hx.top :=
  fun _ _ l => add_le_add_right ((W.pole_le ..).mpr l) _

variable (c' : hx.Paid hy d a' b')
variable (x : a ≤ a') (y : b ≤ b')

include c c' in
lemma sailE_natural :
    hx.sailE hy f a b ≫ (Γ hy.sys).map (homOfLE (hy.top_mono y)) =
      (Γ hx.sys).map (homOfLE (hx.top_mono x)) ≫ hx.sailE hy f a' b' :=
  ((c.agrees₂ c' f).map (sections ..)).square _ _
    (hx.gain_exact hy a b) (hx.gain_exact hy a' b')

variable (s : (f.advance (hx.gain hy a b)).Snips (W.pin p.root v t) (W.pin q.root v u))
include s

include c in
lemma sailR_eq
    (snips : f.Snips (W.pin p.root v t) (W.pin q.root v u))
    (le : hx.top a + d ≤ hy.top b) :
    hx.sailR hy f v a b t u =
      (f.snip (W.pin p.root v t) (W.pin q.root v u)).Γ.app _ _ le :=
  (((c.agrees f).snip s snips).map (sections ..)) _ _ (hx.gain_exact hy a b) le

include c c' in
lemma sailR_natural
    (s' : (f.advance (hx.gain hy a' b')).Snips (W.pin p.root v t) (W.pin q.root v u)) :
    hx.sailR hy f v a b t u ≫ (Γ (hy.sysR v u)).map (homOfLE (hy.top_mono y)) =
      (Γ (hx.sysR v t)).map (homOfLE (hx.top_mono x)) ≫ hx.sailR hy f v a' b' t u :=
  (((c.agrees₂ c' f).snip s s').map (sections ..)).square _ _
    (hx.gain_exact hy a b) (hx.gain_exact hy a' b')

lemma sailR_comm :
    (Γmap (QSlot.π hx.sys [W.pin p.root v t])).app (hx.top a) ≫ hx.sailR hy f v a b t u =
      hx.sailE hy f a b ≫ (Γmap (QSlot.π hy.sys [W.pin q.root v u])).app (hy.top b) := by
  have := congrArg (sections ..).map (s.comm _ _ (hx.gain_exact hy a b))
  rw [Functor.map_comp,Functor.map_comp] at this
  exact this

omit s

namespace Sail
variable (h : hx.Sail hy r m f)
variable (pay : W.Pays r a b)

include h pay

lemma onE_of_le (le : hx.top a + d ≤ hy.top b) :
    hx.OnE hy a b m (f.Γ.app _ _ le) :=
  (h.onE pay).congr (fun _ => rfl) (sailE_eq le (h.paid pay))

lemma snips (tail : W.Pays r (a - v.single t) (b - v.single u)) :
    (f.advance (hx.gain hy a b)).Snips (W.pin p.root v t) (W.pin q.root v u) := by
  simpa using Paid.snips le_sup_right le_sup_right (h.paid pay) (h.paid (pay.clamp tail)) f

lemma snipsR {k l k' l'} (ha : v.get a = -k) (hb : v.get b = -k')
    (stop : W.DepthPay r v l l') :
    (f.advance (hx.gain hy a b)).Snips (W.pin p.root v (l-k)) (W.pin q.root v (l'-k')) := by
  apply h.snips pay
  rw [away_mark ha,away_mark hb]
  exact pay.set stop

omit pay

lemma allows {k l : W.Depth} (q : W.DepthPay r v k l) (i) :
    ((m i).localMap (v i)).Allows (k i) (l i) := by
  obtain ⟨a,b,p,ha,hb⟩ := q.caps h.funded
  have z := (h.onE p).allows i (v i)
  change ((m i).localMap (v i)).Allows (-(v.get a i)) (-(v.get b i)) at z
  simpa [ha,hb] using z

lemma congr {n} (e : ∀ i, m i = n i) :
    hx.Sail hy r n f := funext e ▸ h

lemma restrict {r' : W.α → Ration} (g : W.Funded r')
    (i : ∀ {a b}, W.Pays r' a b → W.Pays r a b) :
    hx.Sail hy r' m f :=
  ⟨g,fun p => h.paid (i p),fun p => h.onE (i p)⟩

end Sail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
