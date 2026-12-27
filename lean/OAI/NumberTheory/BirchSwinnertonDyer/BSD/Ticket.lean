module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSize

/-!
# Tickets obtained by encoding at the ports
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 SharedCat QSlot _root_.CategoryTheory CategoryTheory Log Couple
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {q : Couple}
  {ℓ : Nat.Primes} {i j k : Bool}
  {I : Type} {b : Budget I}


section Unary
variable (R) (x : ℝ)

abbrev glance (D : Pole) (s t : ℝ) :
    (R.sWire (realAxis x)).obj D ⟶ R.arch x s t :=
  (AP s t).read (R.sWire (realAxis x)) D

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Loads.meets {D : Pole} {s : ℝ} (h : D.Loads s) (t : ℝ) :
    (AP s t).Matches D := fun v _ => (h v).trans (by simp [AP])

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Loads.below {D : Pole} {s : ℝ} (h : D.Loads s) (t : ℝ) :
    (AP s t).Below D := fun v _ => (h v).le.trans (by simp [AP])

structure Clear (D : Pole) (s t : ℝ) : Prop where
  loads : D.Loads s
  ord : s ≤ t
  span : t - s ≤ D.width

namespace Clear
variable {D : Pole} {s t : ℝ}

lemma stop (h : Clear D s t) : t ≤ D.width + s := (sub_le_iff_le_add).mp h.span

lemma width (h : Clear D s t) : D.width = (AP s (D.width + s)).depth.width := by
  have : 0 ≤ D.width := (sub_nonneg.mpr h.ord).trans h.span
  simp [AP,posPart_eq_self.mpr this]

def lens (h : Clear D s t) :=
  Pane.readIso (R.binary_sWire (realAxis x)) (h.loads.meets (D.width+s)) h.width

def replay (h : Clear D s t) :
    R.arch x s t ⟶ (R.sWire (realAxis x)).obj D :=
  crop R x s t s (D.width+s) ≫ (h.lens R x).inv


lemma retrace (h : Clear D s t) : h.replay R x ≫ glance R x D s t = 𝟙 _ := by
  have bin := R.binary_sWire (realAxis x)
  have e : (h.lens R x).hom ≫ crop R x s (D.width+s) s t = glance R x D s t :=
    Pane.read_crop _ bin le_rfl h.stop (h.loads.below _)
  rw [← e,replay,Category.assoc,Iso.inv_hom_id_assoc]
  exact (Pane.crop_comp _ bin (Set.inter_subset_left.trans
    (Set.Ico_subset_Ico le_rfl h.stop))).trans (Pane.crop_id _ bin _ _)

lemma iso (h : Clear D s t) (e : t = D.width + s) : IsIso (glance R x D s t) := by
  cases e
  change IsIso (h.lens R x).hom
  infer_instance

variable {D : I → Pole} {s t : I → ℝ}

lemma tidy (z : I → ℝ) (w : WidthOK b D) (h : ∀ n, Clear (D n) (s n) (t n)) :
    R.plot.GoodOver b (fun n => glance R (z n) (D n) (s n) (t n)) ∧
    R.plot.GoodOver b (fun n => (h n).replay R (z n)) := by
  have long : WidthOK b (fun n => (AP (s n) ((D n).width + s n)).τ) := by
    simpa only [AP,WidthOK.band_iff,add_sub_cancel_right] using (WidthOK.pole_iff.mp w)
  have short := WidthOK.band_shorter long (fun n => Set.Ico_subset_Ico le_rfl (h n).stop)
  have tw := R.tidy_sWire b (fun n => realAxis (z n))
  exact ⟨tw.pane_read w short (fun n => ((h n).loads.below _).fits),
    (tw.crop short long).comp (tw.pane_readIso_inv w _ _)⟩

end Clear
end Unary

namespace Port

abbrev s (p : Port i) (x : Bool) := (p.panel x).s
abbrev t (p : Port i) (x : Bool) := (p.panel x).t
abbrev D (p : Port i) (x : Bool) := (p.panel x).pole

variable (R q) in
abbrev page (p : Port i) :=
  q.bands R (p.s false) (p.t false) (p.s true) (p.t true)

variable (R) in
abbrev rd (x : ℝ) (p : Port i) (j : Bool) :=
  glance R x (p.boosted j) (p.s j) (p.t j)

variable (R q) in
def printPage (p : Port i) : p.board R q ⟶ p.page R q :=
  (q.K R).map (p.rd R q.x false) (p.rd R q.y true)

variable {p : Port i}

lemma loads (p : Port i) (j) : (p.boosted j).Loads (p.s j) := by
  intro x
  rw [boosted,Pole.add_apply, Panel.pole, (p.panel j).b.loads _ x]
  split_ifs
  · simp [Backdrop.pole]
    rw [PlaceOver.lab,Pole.uniform_inl,x.property,p.pad.finite]
  · simp [s]

namespace Good

lemma clear (h : p.Good) (j) : Clear (p.boosted j) (p.s j) (p.t j) :=
  ⟨p.loads _, h.ordered _, h.boosted_width _⟩

variable (R q)

lemma iso_spec (h : p.Good) (x : ℝ) (e : p.Entire) : IsIso (p.rd R x (!i)) := by
  apply (h.clear _).iso R x
  rw [boosted_spec,Panel.pole,Backdrop.atDepth_width,s,sub_add_cancel]
  exact e

def openPage (h : p.Good) : p.page R q ⟶ p.board R q :=
  (q.K R).map ((h.clear false).replay R q.x) ((h.clear true).replay R q.y)

lemma print (h : p.Good) :
    h.openPage R q ≫ p.printPage R q = 𝟙 _ := by
  rw [openPage, printPage, ← Kronecker.map_comp, rd, rd, Clear.retrace, Clear.retrace,
    Kronecker.map_id]
end Good

lemma cost (R : Realization) [R.World] (Q : I → Couple) {p : I → Port i}
    (c : Cheap b.u p) (h : ∀ n, (p n).Good) :
    R.plot.GoodOver b (fun n => (p n).printPage R (Q n)) ∧
    R.plot.GoodOver b (fun n => (h n).openPage R (Q n)) := by
  have w (j : Bool) : WidthOK b (fun n => (p n).boosted j) :=
    let P : Ctrl b.u Pole := ⟨_,c.boosted j⟩
    .of_sm (b.scaledModerate_of_expLin (mass P).expLin)
  obtain ⟨fx,bx⟩ := Clear.tidy R (fun n => (Q n).x) (w false) (fun n => (h n).clear _)
  obtain ⟨fy,by'⟩ := Clear.tidy R (fun n => (Q n).y) (w true) (fun n => (h n).clear _)
  exact ⟨Plot.Good.kron fx fy, Plot.Good.kron bx by'⟩

abbrev slit (p : Port i) := AP (p.s i) (p.t i)
abbrev slitK (p : Port i) (ℓ : Nat.Primes) := APcut ℓ (p.s i) (p.t i)

lemma slit_files (p : Port i) :
    Files ℓ p.slit (p.boosted i) (p.slitK ℓ) := (p.loads i).files _

lemma slit_plain (p : Port i) :
    Files ℓ p.slit (p.D i) (p.slitK ℓ) := ((p.panel i).b.loads _).files _

variable (t : q.Sight R ℓ)

abbrev Page (p : Port i) := t.δ.obj (p.page R q)

def encode (p : Port i) : Deck t.S p.halt ⟶ p.Page t :=
  (p.launch t).inv ≫ t.δ.map (p.printPage R q)

@[reassoc]
lemma launch_encode (p : Port i) :
    (p.launch t).hom ≫ p.encode t = t.δ.map (p.printPage R q) := Iso.hom_inv_id_assoc ..

namespace Good

variable (h : p.Good)

def decode : p.Page t ⟶ Deck t.S p.halt :=
  t.δ.map (h.openPage R q) ≫ (p.launch t).hom

@[reassoc]
lemma decode_encode :
    h.decode t ≫ p.encode t = 𝟙 _ := by
  rw [decode,Category.assoc, launch_encode, ← t.δ.map_comp,h.print R q,t.δ.map_id]

lemma step_eq : h.halt.guardK ℓ = step i (p.slitK ℓ) := by
  refine Subtype.ext ?_
  rw [Files.step_val p.slit_files,slit,AP,Pane.band_depth,
    posPart_eq_self.mpr (sub_nonneg.mpr (h.ordered i)),Halt.Good.guardK,pin_val]
  rfl

abbrev slitSlot := QSlot (t.S.X 1) [h.halt.guardK ℓ]

def emit : (Γ (h.slitSlot t)).obj (xyRay ℓ p.halt.padded) ⟶ p.Page t := by
  cases i
  · exact (t.openX p.entry p.slit_files h.step_eq).inv ≫
      t.δ.map ((q.K R).map (𝟙 _) (p.rd R q.y true))
  · exact (t.openY p.entry p.slit_files h.step_eq).inv ≫
      t.δ.map ((q.K R).map (p.rd R q.x false) (𝟙 _))

omit [R.World] in
private lemma iso_k {X X' : RawOver (q.left R)} {Y Y' : RawOver (q.right R)}
    (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g] :
    IsIso ((q.K R).map f g) := by
  change IsIso (((q.K R).biAdd.iso (asIso f) (asIso g)).hom)
  infer_instance

attribute [local instance] iso_k in
lemma mono_emit (e : p.Entire) : Mono (h.emit t) := by
  cases i
  · change Mono ((t.openX p.entry p.slit_files h.step_eq).inv ≫
      t.δ.map ((q.K R).map (𝟙 _) (p.rd R q.y true)))
    have : IsIso (p.rd R q.y true) := h.iso_spec R q.y e
    infer_instance
  · change Mono ((t.openY p.entry p.slit_files h.step_eq).inv ≫
      t.δ.map ((q.K R).map (p.rd R q.x false) (𝟙 _)))
    have : IsIso (p.rd R q.x false) := h.iso_spec R q.x e
    infer_instance

lemma emit_spec :
    (Γmap (π (t.S.X 1) [h.halt.guardK ℓ])).app _ ≫ h.emit t = p.encode t := by
  rw [← cancel_epi (p.launch t).hom, launch_encode, ← Category.assoc,launch]
  cases i
  · rw [← t.read_openX _ p.slit_files h.step_eq, Category.assoc]
    change _ ≫ _ ≫ (t.openX p.entry p.slit_files h.step_eq).inv ≫
      t.δ.map ((q.K R).map (𝟙 _) (p.rd R q.y true)) = _
    rw [Iso.hom_inv_id_assoc, ← t.δ.map_comp, ← Kronecker.map_comp, Category.comp_id,
      Category.id_comp]; rfl
  · rw [← t.read_openY _ p.slit_files h.step_eq, Category.assoc]
    change _ ≫ _ ≫ (t.openY p.entry p.slit_files h.step_eq).inv ≫
      t.δ.map ((q.K R).map (p.rd R q.x false) (𝟙 _)) = _
    rw [Iso.hom_inv_id_assoc, ← t.δ.map_comp, ← Kronecker.map_comp, Category.comp_id,
      Category.id_comp]; rfl

variable {T : Primary}

/-- Modified encoding, one row. -/
def record (k : T.obj.ι) : Hold t.S T p.halt ⟶ p.Page t :=
  (Γmap (π _ [h.halt.guardK ℓ])).app _ ≫
  (Γmap (color t.S T _ i p.a k)).app _ ≫
  (Γ _).go ((xyRay ℓ).monotone' h.halt.le) ≫
  h.emit t

variable {t} {C : Obj t.S.P}
  {x y : C ⟶ Deck t.S p.halt}

lemma scout_emit (x : C ⟶ Deck t.S p.halt) :
    scout x _ ≫ h.emit t = x ≫ p.encode t := by rw [scout,castRay,Category.assoc,h.emit_spec]

lemma agrees_show (f : Agrees t.S h.halt x y) :
    x ≫ p.encode t = y ≫ p.encode t := by
  have u := Both.climbs f
  rw [climb_self,climb_self] at u
  rw [← h.scout_emit,← h.scout_emit,u]

lemma agrees_of (e : p.Entire) (f : x ≫ p.encode t = y ≫ p.encode t) :
    Agrees t.S h.halt x y := by
  have := h.mono_emit t e
  refine ⟨le_rfl,le_rfl,?_⟩
  rwa [climb_self,climb_self, ← cancel_mono (h.emit t),scout_emit,scout_emit]

variable {k : T.obj.ι} {v : C ⟶ Hold t.S T p.halt}

lemma record_emit (v : C ⟶ Hold t.S T p.halt) :
    climb (castRay (scout v _) (color t.S T _ i p.halt.a k))
      ((xyRay ℓ).monotone' h.halt.le) ≫ h.emit t = v ≫ h.record t k := by
  simp only [castRay,scout,climb,Category.assoc]
  rfl

lemma signals_show (f : Signals t.S h.halt k x v) :
    x ≫ p.encode t = v ≫ h.record t k := by
  have u := Both.climbs f
  rw [climb_self] at u
  rw [← h.scout_emit,← h.record_emit,u]

lemma signals_of (e : p.Entire) (f : x ≫ p.encode t = v ≫ h.record t k) :
    Signals t.S h.halt k x v := by
  have := h.mono_emit t e
  refine ⟨le_rfl,(xyRay ℓ).monotone' h.halt.le,?_⟩
  rwa [climb_self, ← cancel_mono (h.emit t),scout_emit,record_emit]

end Good
end Port

variable {T : Primary} {r : Passage i j k}

/-- An integral ticket valid on all journeys. -/
def Ticket (h : r.Good T) (f : r.start.page R q ⟶ r.finish.page R q) : Prop :=
  ∀ (ℓ : Nat.Primes) (t : q.Sight R ℓ)
    {C : Obj t.S.P} {x : C ⟶ Deck t.S r.start.halt} {z : C ⟶ Deck t.S r.finish.halt},
    Journey t.S h x z → (x ≫ r.start.encode t) ≫ t.δ.map f = z ≫ r.finish.encode t

lemma Sailable.ticket {h : r.Good T}
    {g : r.start.board R q ⟶ r.finish.board R q} (s : Sailable h g) :
    Ticket h (h.start.openPage R q ≫ g ≫ r.finish.printPage R q) := by
  intro ℓ t C x z j
  let v := (x ≫ r.start.encode t) ≫ t.δ.map (h.start.openPage R q)
  have e : (v ≫ (r.start.launch t).hom) ≫ r.start.encode t = x ≫ r.start.encode t := by
    rw [Category.assoc,Port.launch_encode]
    unfold v
    rw [Category.assoc, ← t.δ.map_comp,h.start.print R q,t.δ.map_id,Category.comp_id]
  have agree := h.journey_agree t.S ((s ℓ t).pre v) j (h.start.agrees_of h.entire e)
  rw [← h.finish.agrees_show agree,Category.assoc v,Category.assoc (t.δ.map g),Port.launch_encode]
  simp only [v,t.δ.map_comp,Category.assoc]

variable (R) in
theorem tickets (Q : I → Couple) {r : I → Passage i j k}
    (c : Passage.Cheap b.u r) (h : ∀ n, (r n).Good T) :
    ∃ f : ∀ n, (r n).start.page R (Q n) ⟶ (r n).finish.page R (Q n),
      R.plot.GoodOver b f ∧ ∀ n, Ticket (h n) (f n) := by
  obtain ⟨g,cheap,s⟩ := embark (b := b) (Q := Q) (R := R) c h
  have x := Port.cost R Q (b := b) c.start (fun n => (h n).start)
  have y := Port.cost R Q (b := b) c.finish (fun n => (h n).finish)
  refine ⟨_, ?_, fun n => (s n).ticket⟩
  exact x.2.comp (Plot.GoodOver.comp (f := g) cheap y.1)

lemma Ticket.record (t : q.Sight R ℓ) {h : r.Good T} {f}
    (g : Ticket (R := R) (q := q) h f)
    {C : Obj t.S.P} (v : C ⟶ Hold t.S T r.start.halt) :
    ∃ u : C ⟶ Hold t.S T r.finish.halt, ∀ k,
      (v ≫ h.start.record t k) ≫ t.δ.map f = u ≫ h.finish.record t k := by
  obtain ⟨u,hu⟩ := h.journey_signals t.S v
  refine ⟨u,fun k => ?_⟩
  obtain ⟨z,j⟩ := h.journey t.S ((v ≫ h.start.record t k) ≫ h.start.decode t)
  have e : ((v ≫ h.start.record t k) ≫ h.start.decode t) ≫ r.start.encode t =
      v ≫ h.start.record t k := by
    rw [Category.assoc,h.start.decode_encode, Category.comp_id]
  rw [← e,g ℓ t j]
  exact h.finish.signals_show (hu _ _ j k (h.start.signals_of h.entire e))


lemma Port.Good.epi {p : Port i} (h : p.Good) (t : q.Sight R ℓ) :
    Epi (p.encode t) :=
  (SplitEpi.mk (h.decode t) (h.decode_encode t)).epi

/-! ## Joint sight -/

namespace Couple

def Sight.glass (t : q.Sight R ℓ) (X : RawOver (q.pair R)) :
    (R.eye ℓ t.n).obj X.raw ≅ t.S.apply.obj (t.δ.obj X) :=
  (t.S.applyReps.app (t.test.obj X)).symm

@[reassoc]
lemma Sight.glass_map (t : q.Sight R ℓ) {X Y : RawOver (q.pair R)} (f : X ⟶ Y) :
    (R.eye ℓ t.n).map f.raw ≫ (t.glass Y).hom =
      (t.glass X).hom ≫ t.S.apply.map (t.δ.map f) :=
  t.S.applyReps.inv.naturality (t.test.map f)

lemma sight_ext {X Y : RawOver (q.pair R)} {f g : X ⟶ Y}
    (h : ∀ (ℓ : Nat.Primes) (t : q.Sight R ℓ), t.δ.map f = t.δ.map g) :
    f = g := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have e (t : q.Sight R p) : t.test.map f = t.test.map g :=
    (reps t.S.P).map_injective (h p t)
  exact (R.refine p).jointly_point (q.block.map phy) (fun n => e ⟨n⟩)

end Couple
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
