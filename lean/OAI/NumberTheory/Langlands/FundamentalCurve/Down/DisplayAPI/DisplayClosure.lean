module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.DisplayAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book.Visible
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track.Venue
import OAI.NumberTheory.Langlands.TFun.EquivBack
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Horizontal display

Here in `Display` we build
the DisplayAPI. Guide:

* Mirror: A port saturates a subquotient relation iff the forms
  attached by House do. Thus one can use P1's calculus of segments
  of forms for port saturation (degree difference rule for every cut
  in raw coordinates; direct sum; identity relation). Likewise graph
  criterion for integral arrows.
* Venue: A camera = trimmed model (bundle) with given generic framing
  into Raw; gives a boat via identification Raw ≅ unrestricted generic.
  Thus plays (pin-thread across cameras) detected by port graph price.
  Restate House's recovery properties for such plays. Importantly we
  don't need T→L full on generics to realize *integral* arrows (the
  coherent functor is an equivalence).
* Lot: Fix horizontal situation ("Book"). Given active preset, roll
  the row ports into the root. In each column thereof, pricing on
  regular cuts exactly matches atelier data (via Illustration).
  Thus for any atelier column subquotient relation, we can saturate it
  in ports. Say an atelier model owns such a port if arising from
  a presentation of that model. Define reads: cameras fitting owned
  ports.
* Plays: Thus price of every atelier cut still matches (on owned ports).
  Sums are still owned. Hence good arrows lift to plays. In particular
  if a model is read in two ways, we have plays both ways over identity.
  Since any presentation yields a reading, it follows *any* reading
  fits a port for each presentation.
* Moves: For a model presented by a column, to construct a seat, take
  the saturation in ports from above. This still works on sliding all
  row ports and seat port, preserving stepwise tensors, sums,
  saturation on clear cuts (up to same form in House).
* Visible: For a.e. strike, the optimizer in a reading also uniquely
  optimizes the port (even over Raw, via strength T→L). At a *common*
  optimizer for paired readings we use a common presentation to lift
  visibility to the hypothesis in Cabinet.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

theorem DisplayAPI.proved [Serre.Available.{0}] : DisplayAPI := by
  constructor
  · intro _ _ _ _ _ m l
    have h := l.under_isEquiv
    let g := m.gT.seq (l.under.inverse h)
    let e : TI m.gT (g.seq l.under) := by
      dsimp only [g]
      simpa only [TFun.seq_id, TFun.seq_assoc] using (l.under.ε h).symm.pre m.gT
    refine ⟨g,e,?_⟩
    have s : m.gT.toAF.Scales 1 :=
      ⟨m.exactG, fun X => (m.rank_eq X).trans (one_mul _).symm, zero_le_one⟩
    exact AF.Scales.of_seq_one (s.of_iso e.toAI) l.under_scales
  · intros
    exact Track.venue ‹_› ‹_›
  · intro _ _ _ _ _ _ _ _ _ _ _ _ r _ _ _ _ p hp law idle
      _ _ _ _ s _ k ρ hk _ _ _ S Z z g o tight ill
    exact ⟨_, Show.Book.working ⟨hp,law,idle,k,ρ,s,hk,tight,Z,z,o,ill⟩ r⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
