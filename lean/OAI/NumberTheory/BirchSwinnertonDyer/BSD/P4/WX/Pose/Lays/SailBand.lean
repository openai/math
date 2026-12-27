module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FullMotion

/-!
# From high sections to arbitrary band formulas

Given `Sail` (motion registered on high sections), we obtain the formula
for the motion on band maps, at any paid pair of caps, with the ending
depths also paid.

Proof:
* If caps high, including after length payment on source, read from E.
  Use quotient by the pin. See `sailR_comm`, `OnE.readR`.
* For general caps, raise away. See `sailR_natural`, `onR_increase`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays

open P2 SharedCat _root_.CategoryTheory CategoryTheory WireBox.Records

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable {hx : p.Lays X} {hy : q.Lays Y}
variable {a b : W.Cap} {k k' l l' : W.Depth} {v : W.Plc}

attribute [local irreducible] Γ Γmap

abbrev cabinR (hx : p.Lays X) (v a t) := (Γ (hx.sysR v t)).obj (hx.top a)

abbrev cabinB (hx : p.Lays X) (v : W.Plc) (k l : W.Depth) :=
  hx.cabinR v (v.single (-k)) (l-k)

/-- In the full marker convention: formula for band motion. -/
abbrev OnR (hx : p.Lays X) (hy : q.Lays Y)
    (v : W.Plc) (l l') (ha : v.get a = -k) (hb : v.get b = -k') (m : LocalMoves X Y v)
    (g : hx.cabinR v a (l-k) ⟶ hy.cabinR v b (l'-k')) :=
  hx.records.OnR hy.records v l l' ha hb m g

/-- Alias for OnB with slots used explicitly as the Hom endpoints
(eases defeq cost for Sat formulas). -/
abbrev ScribeB (hx : p.Lays X) (hy : q.Lays Y)
    (v : W.Plc) (k l k' l') (m : LocalMoves X Y v)
    (g : hx.cabinB v k l ⟶ hy.cabinB v k' l') :=
  hx.records.ScribeB hy.records v k l k' l' m g

lemma onR_single_iff {n} {g : hx.cabinB v k l ⟶ hy.cabinB v k' l'} :
    hx.OnR hy v l l' (v.get_single (-k)) (v.get_single (-k')) n g ↔
      hx.ScribeB hy v k l k' l' n g :=
  onR_single_core

abbrev Moves.localMap (m : Moves X Y) (v : W.Plc) : LocalMoves X Y v :=
  fun i => (m i).localMap (v i)

namespace Sail

variable {d} {f : Sat hx.sys hy.sys d} {r} {m : Moves X Y}
variable (h : hx.Sail hy r m f) (pay : W.Pays r a b)
variable (ha : v.get a = -k) (hb : v.get b = -k') (stop : W.DepthPay r v l l')
include h pay stop

lemma onR_high (x : hx.wireBox.High a) (y : hy.wireBox.High b)
    (x' : hx.wireBox.High (v.set a (-l))) :
    hx.OnR hy v l l' ha hb (m.localMap v)
      (hx.sailR hy f v a b (l-k) (l'-k')) := by
  have hE : hx.records.ScribeE hy.records a b m (hx.sailE hy f a b) := h.onE pay
  exact hE.read_core ha hb (h.allows stop) x y x' (sailR_comm (h.snipsR pay ha hb stop))

lemma onR :
    hx.OnR hy v l l' ha hb (m.localMap v)
      (hx.sailR hy f v a b (l-k) (l'-k')) := by
  obtain ⟨a',b',pay',ia,ib,ea,eb,x,y⟩ := pay.raise h.funded v
    (hx.wireBox.ceil ⊔ (hx.wireBox.ceil - (-l - -k))) hy.wireBox.ceil
  have ha' := ea.trans ha
  have hb' := eb.trans hb
  obtain ⟨x,x'⟩ := sup_le_iff.mp x
  have x₂ : hx.wireBox.High (v.set a' (-l)) := by
    rw [WireBox.High,Places.deg_set,ha']
    exact sub_le_iff_le_add.mp x'
  refine (onR_increase ia ib ?_).mpr (h.onR_high pay' ha' hb' stop x y x₂)
  exact sailR_natural (h.paid pay) (h.paid pay') ia ib
    (h.snipsR pay ha hb stop) (h.snipsR pay' ha' hb' stop)

/-- If the endpoints pay the degree, and marks allow snipping the nominal
arrow itself. -/
lemma onR_of_le (le : hx.top a + d ≤ hy.top b)
    (s : f.Snips (W.pin p.root v (l-k)) (W.pin q.root v (l'-k'))) :
    hx.OnR hy v l l' ha hb (m.localMap v)
      ((f.snip (W.pin p.root v (l-k)) (W.pin q.root v (l'-k'))).Γ.app _ _ le) := by
  rw [← sailR_eq (h.paid pay) (h.snipsR pay ha hb stop) s le]
  exact h.onR pay ha hb stop

omit pay

/-- The formula for OnB if the literal single-place poles are paid. -/
lemma onB (p : W.Pays r (v.single (-k)) (v.single (-k'))) :
    hx.ScribeB hy v k l k' l' (m.localMap v)
      (hx.sailR hy f v (v.single (-k)) (v.single (-k')) (l-k) (l'-k')) :=
  onR_single_iff.mp (h.onR p _ _ stop)

lemma exists_onB_aux (start : W.DepthPay r v k k') :
    ∃ g, hx.OnB hy v k l k' l' (m.localMap v) g := by
  obtain ⟨a,b,s,ha,hb⟩ := start.caps h.funded
  exact ⟨_,(h.onR s ha hb stop).onB⟩

end Sail
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays
