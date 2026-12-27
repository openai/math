module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Booth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Meter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Charge

/-!
A paired concrete representative for a ward (which lives in the corresponding
*abelian* categories). Extract actual sharp price statements by conjugating
back over these representatives.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory

open P2 P4
variable {W : Store} {A B : Obj W.O}

/-- A pair of concrete representatives. -/
structure Twin (x : Ward W A) (a : W.O) where
  ordinary : RepBy A a
  sharp : W.S
  precise : RepBy x.rep sharp

namespace Twin

variable {x : Ward W A} {y : Ward W B} {a b : W.O}
variable (p : Twin x a) (q : Twin y b)

/-- The ordinary and sharp representatives are themselves identified over the
comparison category. Thus for instance we can transfer an efficient meter from
the sharp side to measure a map on the ordinary side. -/
def rig : Rig W.relax (W.rinse.obj a) :=
  ⟨p.sharp, (p.precise.change W.relax).sendIso (p.ordinary.change W.rinse) x.iso⟩

abbrev offer := (p.ordinary.change W.rinse).send (q.ordinary.change W.rinse)

lemma offer_map (f : A ⟶ B) :
    p.offer q ((Obj.change W.rinse).map f) = W.rinse.map (p.ordinary.send q.ordinary f) :=
  RepBy.change_send ..

lemma lift {f} (h : x.rig.Lift y.rig f) : p.rig.Lift q.rig (p.offer q f) := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨p.precise.send q.precise g, ?_⟩
  have r := (p.ordinary.change W.rinse).rel_send (p.precise.change W.relax) x.iso.inv
  have s := (q.precise.change W.relax).rel_send (q.ordinary.change W.rinse) y.iso.hom
  exact (r.comp (((p.precise.rel_send q.precise g).change W.relax).comp s)).send.symm

lemma lift_paid {f} (h : x.Paid y f) :
    p.rig.Lift q.rig (W.rinse.map (p.ordinary.send q.ordinary f)) := by
  rw [← offer_map]
  exact lift _ _ h

lemma lsm {f} (h : x.PSM y f) :
    p.rig.LSM q.rig (W.rinse.map (p.ordinary.send q.ordinary f)) := by
  obtain ⟨hl,g,hg,e⟩ := h
  rw [← offer_map]
  exact ⟨lift _ _ hl, _, lift _ _ hg,
    by unfold offer; rw [← RepBy.send_comp, e, RepBy.send_id]⟩

lemma lse {f} (h : x.PSE y f) :
    p.rig.LSE q.rig (W.rinse.map (p.ordinary.send q.ordinary f)) := by
  obtain ⟨hl,g,hg,e⟩ := h
  rw [← offer_map]
  exact ⟨lift _ _ hl, _, lift _ _ hg,
    by unfold offer; rw [← RepBy.send_comp, e, RepBy.send_id]⟩

section
variable {V : Store}

def key : SpanKey W.T := ⟨p.rig.iso⟩

@[instance_reducible] def hike (q : Aisle W V) :
    Twin (x.hike q) (q.O.obj a) where
  ordinary := p.ordinary.change q.O
  sharp := q.S.obj p.sharp
  precise := p.precise.change q.S

private theorem send_across {F G : W.S ⥤ V.T} {F' G' : W.O ⥤ V.T}
    [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    (s : F = G) (o : F' = G')
    (e : (Obj.change G).obj x.rep ≅ (Obj.change G').obj A) :
    SpanKey.mk ((p.precise.change F).sendIso (p.ordinary.change F')
        (Aisle.across s o _ _ e)) =
      SpanKey.mk ((p.precise.change G).sendIso (p.ordinary.change G') e) := by
  cases s; cases o; rfl

theorem strict_key
    {O : W.O ⥤ V.O} {S : W.S ⥤ V.S} {T : W.T ⥤ V.T}
    [O.Additive] [S.Additive] [T.Additive]
    {o : O ⋙ V.rinse = W.rinse ⋙ T} {s : S ⋙ V.relax = W.relax ⋙ T} :
    (p.hike (Aisle.strict O S T o s)).key = p.key.map T :=
  (p.send_across s o ((Obj.change T).mapIso x.iso)).trans (congrArg SpanKey.mk
    (Iso.ext ((p.precise.change W.relax).change_send (p.ordinary.change W.rinse) T x.iso.hom)))

end

end Twin
end BSD.P5.Windfall.Gauge
end

/-!
Work with concrete charts as virtual-projective representatives on both
sides. At a premium ward the same charts work.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory

open P2 P4 Log

variable {α I : Type} {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {cash : Bool}

variable {A A' : Obj (House R b.loose B)}

/-- Representatives concretely charted in both categories. -/
structure Tab (x : Ward (booth R b B cash) A) (a : House R b.loose B) extends Twin x a where
  chart : a.IsConcrete
  chartSharp : sharp.IsConcrete

namespace Tab

private lemma concrete
    {K : Type} [Ring K] {L : Plot K} {s : α → Subring K}
    {X : Obj (VP L b s)} (h : (reps _).essImage X) :
    ∃ V, Nonempty (RepBy X V) ∧ V.IsConcrete := by
  obtain ⟨U,⟨r⟩⟩ := RepBy.exists_repBy h
  obtain ⟨p,hp⟩ := U.has
  let t := L.trivialization b s
  exact ⟨_, ⟨r.post (t.presentIso hp)⟩, t.isConcrete _⟩

omit [R.World] in theorem mk_sharp {X : Obj (Shed R b B cash)} (h : (reps _).essImage X) :
    ∃ V, Nonempty (RepBy X V) ∧ V.IsConcrete :=
  concrete h

@[instance_reducible] def pick (x : Ward (booth R b B cash) A) {a : House R b.loose B}
    (r : RepBy A a) (ha : a.IsConcrete) (h : (reps _).essImage x.rep) :
    Tab x a where
  ordinary := r
  chart := ha
  sharp := (mk_sharp h).choose
  precise := (mk_sharp h).choose_spec.1.some
  chartSharp := (mk_sharp h).choose_spec.2

section
variable (cash) {V : House R b B}

@[instance_reducible] def same (h : V.IsConcrete) :
    Tab (premium R b B ((reps _).obj V) cash) ((ease R b B).obj V) where
  ordinary := RepBy.refl _
  sharp := (step R b B cash).obj V
  precise := RepBy.refl _
  chart := V.license_pull h _ b.linLe_loose.le
  chartSharp := (drain R cash).isConcrete _ h

private lemma of_clear {X : Type*} [Category* X] {a : X} (e : a ≅ a) (x : X)
    (h : SpanKey.mk e = SpanKey.mk (Iso.refl x)) :
    e.hom = 𝟙 _ := by
  obtain ⟨rfl,_,q⟩ := SpanKey.mk.inj h
  rw [eq_of_heq q]
  rfl

lemma same_iso (h : V.IsConcrete) : (same cash h).rig.iso.hom = 𝟙 _ := by
  dsimp only [same, Twin.rig, RepBy.sendIso_hom]
  obtain ⟨x,hx⟩ := premium_clear R b B ((reps _).obj V) cash
  erw [of_clear (premium R b B ((reps _).obj V) cash).iso x hx]
  exact RepBy.send_id _

end

variable {x : Ward (booth R b B cash) A} {y : Ward (booth R b B cash) A'} {a a' : House R b.loose B}
  (p : Tab x a) (q : Tab y a')

abbrev center : Shed R b.loose B cash := (booth R b B cash).rinse.obj a
abbrev edge : Shed R b.loose B cash := (booth R b B cash).relax.obj p.sharp
abbrev bridge : p.edge ≅ center (a := a) (cash := cash) := p.rig.iso

lemma chart_edge : p.edge.IsConcrete :=
  p.sharp.license_pull p.chartSharp _ b.linLe_loose.le

include p in lemma chart_center :
    (center (a := a) (cash := cash)).IsConcrete :=
  (drain R cash).isConcrete _ p.chart

lemma good_hom : (fund R cash).Good b.loose (VP.matrices p.bridge.hom.raw) :=
  (VP.good_iff_concrete p.chart_edge p.chart_center _).mp p.bridge.hom.good

lemma good_inv : (fund R cash).Good b.loose (VP.matrices p.bridge.inv.raw) :=
  (VP.good_iff_concrete p.chart_center p.chart_edge _).mp p.bridge.inv.good

lemma good_sharp (f : p.sharp ⟶ q.sharp) :
    (fund R cash).Good b (VP.matrices f.raw) :=
  (VP.good_iff_concrete p.chartSharp q.chartSharp _).mp f.good

end Tab
end BSD.P5.Windfall.Gauge
end

/-!
# Turning tabs into meters

In a sharp concrete representative the matrices themselves are cheap.
We can meter the underlying ordinary objects by transporting to these
sharp instruments. As they need not have integral idempotents, display
them there on the free disk.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory
open P2 P4 Log Transfer

namespace Tab

variable (C : Context) {α I : Type} {u : α → ℝ} {s : α → Set ℝ}
  {B : α → AxBlock ℝ I} (room : ∀ i, (B i).s ⊆ C.model.spread (s i))
  {cash : Bool}

abbrev base := Raw.baseChange (vein C.R)
abbrev lift := Raw.baseChange (ore C.R)

section cost
variable {M N : RawSeq C α}
abbrev oreArrow (f : ∀ i, (base C).obj (M i) ⟶ (base C).obj (N i)) : RawArrow M N :=
  fun i => (lift C).map (f i)

include room
variable (cash)

lemma warrant (f : ∀ i, (base C).obj (M i) ⟶ (base C).obj (N i))
    (hg : (fund C.R cash).Good (Budget.quick u).loose (VP.matrices f))
    (ho : ∀ i, (f i).over (patch C.R (B i).s)) : Warrant u s (oreArrow C f) :=
  ⟨fun i j k => C.R.paletteΛ.live.mono (room i) (ore_patch _ (ho i j k)),
    ordinary_loose (F := f) _ cash hg⟩

lemma stamp (f : ∀ i, (base C).obj (M i) ⟶ (base C).obj (N i))
    (hg : (fund C.R cash).Good (Budget.quick u) (VP.matrices f))
    (ho : ∀ i, (f i).over (patch C.R (B i).s)) : Stamp u s (oreArrow C f) :=
  let hf := quick_fund (F := f) _ cash hg
  ⟨fun i j k => C.R.paletteΛ.live.mono (room i) (ore_patch _ (ho i j k)), ⟨hf.1,hf.2⟩⟩
end cost

variable {A A' : Obj (House C.R (Budget.quick u).loose B)}
variable {x : Ward (booth C.R (Budget.quick u) B cash) A}
variable {y : Ward (booth C.R (Budget.quick u) B cash) A'}
variable {a a' : House C.R (Budget.quick u).loose B}
  (p : Tab x a) (q : Tab y a')

abbrev disk : RawSeq C α :=
  fun i => Raw.free _ (p.edge.raw i).shape

lemma disk_proj (i) : ((base C).obj (p.disk C i)).proj = 1 :=
  Matrix.map_one (vein C.R) (map_zero _) (map_one _)

def put (i) : (base C).obj (a.raw i) ⟶ (base C).obj (p.disk C i) :=
  Raw.hom (p.bridge.inv.raw i).matrix (p.bridge.inv.raw i).right_matrix (by rw [disk_proj]; exact Matrix.one_mul _)

def run (i) : (base C).obj (p.disk C i) ⟶ (base C).obj (a.raw i) :=
  Raw.hom (p.bridge.hom.raw i).matrix (by rw [disk_proj]; exact Matrix.mul_one _) (p.bridge.hom.raw i).left_matrix

lemma agreed (i) : oreArrow C (p.put C) i ≫ oreArrow C (p.run C) i = 𝟙 _ := by
  have h : p.put C i ≫ p.run C i = 𝟙 _ := Proj.Hom.ext_matrix
    (congrArg (fun f => (f.raw i).matrix) p.bridge.inv_hom_id)
  exact ((lift C).map_comp _ _).symm.trans ((congrArg (lift C).map h).trans ((lift C).map_id _))

include room

lemma sharpStamp {f} (h : p.rig.Lift q.rig f) :
    Stamp u s (fun i => oreArrow C (p.run C) i ≫ oreArrow C f.raw i ≫ oreArrow C (q.put C) i) := by
  obtain ⟨g,hg⟩ := h
  have e := congrArg (· ≫ q.rig.iso.inv) ((p.rig.ap_eq_iff q.rig g f).mp hg)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at e
  let k (i) := p.run C i ≫ f.raw i ≫ q.put C i
  have m : VP.matrices k = VP.matrices g.raw := congrArg (fun d => VP.matrices d.raw) e.symm
  have a := stamp C (u := u) room cash k
    (m ▸ p.good_sharp q g) (p.bridge.hom ≫ f ≫ q.bridge.inv).over
  refine a.congr fun i => ?_
  dsimp only [oreArrow, k]
  rw [(lift C).map_comp, (lift C).map_comp]

def meter : Meter u s a.raw where
  disk := p.disk C
  put := oreArrow C (p.put C)
  run := oreArrow C (p.run C)
  id := p.agreed C
  over i j k := by
    change (1 : Matrix (p.edge.raw i).shape (p.edge.raw i).shape C.R.A) j k ∈ C.inBlock (s i)
    rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  slim := Budget.quick_fits.mp p.chartSharp.good.row
  put_ok := warrant C room cash (p.put C) p.good_inv p.bridge.inv.over
  run_ok := warrant C room cash (p.run C) p.good_hom p.bridge.hom.over
  stamp := (sharpStamp C room p p (p.rig.lift_id)).congr fun i => by
    have : oreArrow C (VP.Hom.raw (𝟙 ((booth C.R (Budget.quick u) B cash).rinse.obj a))) i = 𝟙 _ :=
      (lift C).map_id _
    rw [this, Category.id_comp]

lemma fare {f} (h : p.rig.Lift q.rig f) :
    (p.meter C room).Fare (q.meter C room) (oreArrow C f.raw) :=
  sharpStamp C room _ _ h

abbrev silkSend (f : A ⟶ A') : RawArrow a.raw a'.raw :=
  fun i => (silk C).map ((p.ordinary.send q.ordinary f).raw i)

omit room in lemma viaVein {M N : Raw C.R.A} (g : M ⟶ N) :
    (lift C).map ((base C).map g) = (silk C).map g :=
  Proj.Hom.ext_matrix rfl

omit room in lemma viaSilk (f : A ⟶ A') :
    oreArrow C
      ((booth C.R (Budget.quick u) B cash).rinse.map (p.ordinary.send q.ordinary f)).raw
      = silkSend C p q f :=
  funext (fun i => viaVein C ((p.ordinary.send q.ordinary f).raw i))

lemma farePaid {f} (h : x.Paid y f) :
    (p.meter C room).Fare (q.meter C room) (silkSend C p q f) := by
  rw [← viaSilk]
  exact fare C room p q (p.toTwin.lift_paid q.toTwin h)

omit room in lemma oreArrow_ret {M N : RawSeq C α}
    {f : ∀ i, (base C).obj (M i) ⟶ (base C).obj (N i)}
    {g : ∀ i, (base C).obj (N i) ⟶ (base C).obj (M i)} (h : ∀ i, f i ≫ g i = 𝟙 _) (i) :
    oreArrow C f i ≫ oreArrow C g i = 𝟙 _ :=
  ((lift C).map_comp _ _).symm.trans
    ((congrArg (lift C).map (h i)).trans ((lift C).map_id _))

lemma seatPSE {f} (h : x.PSE y f) :
    (p.meter C room).HasSeat (q.meter C room) (silkSend C p q f) := by
  rw [← viaSilk]
  obtain ⟨_, g, hg, e⟩ := p.toTwin.lse q.toTwin h
  exact ⟨oreArrow C g.raw, q.fare C room p hg,
    oreArrow_ret C (fun i => congrArg (fun t => t.raw i) e)⟩

lemma retractPSM {f} (h : x.PSM y f) :
    (p.meter C room).HasRetract (q.meter C room) (silkSend C p q f) := by
  rw [← viaSilk]
  obtain ⟨_, g, hg, e⟩ := p.toTwin.lsm q.toTwin h
  exact ⟨oreArrow C g.raw, q.fare C room p hg,
    oreArrow_ret C (fun i => congrArg (fun t => t.raw i) e)⟩

variable (cash) {V : House C.R (.quick u) B} (h : V.IsConcrete)

/-- On a premium the meter uses the given instruments; even put/run are cheap. -/
lemma same_stamp_run : Stamp u s ((same cash h).meter C room).run := by
  let r := same cash h
  refine stamp C room cash (r.run C) ?_ r.bridge.hom.over
  change (fund C.R cash).Good _ (VP.matrices r.rig.iso.hom.raw)
  dsimp only [r]
  rw [same_iso]
  exact r.good_sharp r (𝟙 _)

lemma same_stamp_put : Stamp u s ((same cash h).meter C room).put := by
  let r := same cash h
  refine stamp C room cash (r.put C) ?_ r.bridge.inv.over
  have e := (same cash h).rig.iso.hom_inv_id
  erw [same_iso, Category.id_comp] at e
  change (fund C.R cash).Good _ (VP.matrices r.rig.iso.inv.raw)
  dsimp only [r]
  rw [e]
  exact r.good_sharp r (𝟙 _)

end Tab
end BSD.P5.Windfall.Gauge
end

/-! ### Dropping denominator control -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace BSD.P5.Windfall.Gauge.Tab

open _root_.CategoryTheory CategoryTheory P2 P4 Log Transfer

variable {α I : Type} {B : α → AxBlock ℝ I}

section
variable {R : Realization} [R.World] {b : Budget α}
  {A : Obj (House R b.loose B)} {x : Ward (booth R b B) A} {a : House R b.loose B}
  (p : Tab x a) (cash : Bool)

@[instance_reducible] def opt : Tab (x.opt cash) a where
  toTwin := p.toTwin.hike (rebate R b B cash)
  chart := p.chart
  chartSharp := (refund R cash).isConcrete (fun _ _ h => h) p.chartSharp

lemma key_opt : (p.opt cash).key = p.key.map (easeShed R b.loose B cash) :=
  p.toTwin.strict_key

lemma bridge_opt : (p.opt cash).bridge = (easeShed R b.loose B cash).mapIso p.bridge :=
  eq_of_heq (SpanKey.mk.inj (p.key_opt cash)).2.2
end

variable (C : Context) {u : α → ℝ} {s : α → Set ℝ}

private lemma meter_eq {M : RawSeq C α} {x y : Meter u s M}
    (d : x.disk = y.disk) (p : HEq x.put y.put) (r : HEq x.run y.run) : x = y := by
  cases x; cases y
  cases d; cases p; cases r
  rfl

variable (room : ∀ i, (B i).s ⊆ C.model.spread (s i))
 {A : Obj (House C.R (Budget.quick u).loose B)}
 {x : Ward (booth C.R (Budget.quick u) B) A} {a : House C.R (Budget.quick u).loose B}
 (p : Tab x a) (cash : Bool)

private theorem same_entries {X Y : Shed C.R (Budget.quick u).loose B}
    (f : X ⟶ Y) {g} (h : g = (easeShed _ _ _ cash).map f) (i) :
    (g.raw i).matrix = (f.raw i).matrix := h ▸ rfl

lemma put_opt (i) : (p.opt cash).put C i = p.put C i :=
  Proj.Hom.ext_matrix (same_entries C cash p.bridge.inv
    (congrArg Iso.inv (p.bridge_opt cash)) i)

lemma run_opt (i) : (p.opt cash).run C i = p.run C i :=
  Proj.Hom.ext_matrix (same_entries C cash p.bridge.hom
    (congrArg Iso.hom (p.bridge_opt cash)) i)

lemma meter_opt : (p.opt cash).meter C room = p.meter C room :=
  meter_eq C rfl
    (heq_of_eq (congrArg (oreArrow C) (funext (p.put_opt C cash))))
    (heq_of_eq (congrArg (oreArrow C) (funext (p.run_opt C cash))))

end BSD.P5.Windfall.Gauge.Tab

end
end OAI.NumberTheory.BirchSwinnertonDyer
