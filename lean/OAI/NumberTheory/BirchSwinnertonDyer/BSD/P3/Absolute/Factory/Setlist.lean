module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Installation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Band.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spectrum

/-!
# Playing both kinds of wheels at the completion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {M : FAb}

open scoped FastRoll

variable {m : Mode} {a a' : Wheel C (m.node p)}

abbrev slot (D : Sheet C) (a : Wheel C (m.node p)) (M : FAb) := (D.V a).obj M

abbrev ride (d : D ≤ E) (r : a ≤ a') (M : FAb) : slot D a M ⟶ slot E a' M :=
  (move (a := a) (b := a') d le_rfl r).app M

lemma ride_id (D : Sheet C) (a : Wheel C (m.node p)) (M : FAb) :
    ride (le_refl D) (le_refl a) M = 𝟙 _ := by symm; simp [ride]

@[reassoc] lemma ride_ride {F : Sheet C} {a'' : Wheel C (m.node p)}
    (d : D ≤ E) (e : E ≤ F) (r : a ≤ a') (r' : a' ≤ a'') (M : FAb) :
    ride d r M ≫ ride e r' M = ride (d.trans e) (r.trans r') M := by
  rw [ride,ride,← NatTrans.comp_app,move_move]

abbrev gleam (M : FAb) (a : Wheel C (m.node p)) (U : ZoneAt p) :=
  spot M (v p) U a.val.root

/-- Regular jets as a subobject of the wheel. -/
def grab {m : Mode} (D : Sheet C) (a : Wheel C (m.node p)) (M : FAb) :
    (tune p D a.val M).J 0 ⟶ slot D a M :=
  match m with
  | .disc => 𝟙 _
  | .laur => (tune p D a.val M).jetι 0

instance {m : Mode} {a : Wheel C (m.node p)} : Mono (grab D a M) := by
  cases m
  · exact inferInstanceAs (Mono (𝟙 ((tune p D a.val M).J 0)))
  · exact inferInstanceAs (Mono ((tune p D a.val M).jetι 0))

namespace Band

@[reassoc] lemma grab_ride (d : D ≤ E) (r : a ≤ a') (M : FAb) :
    grab D a M ≫ ride d r M =
      (flow p D E a.val a'.val M).mapJ (clear (.ofWheel d r) p M) ≫ grab E a' M := by
  rw [ride,move_app]
  cases m
  · simp only [grab,Category.id_comp,Category.comp_id]
    rfl
  · exact P4.Wide.Band.Hom.jetι_mapL _ _

@[reassoc] lemma grab_map (D : Sheet C) (a : Wheel C (m.node p)) (f : End M) :
    grab D a M ≫ (D.V a).map f = coeff p D a.val f ≫ grab D a M := by
  cases m
  · simp only [grab,Category.id_comp,Category.comp_id]
    rfl
  · exact P4.Wide.Band.Hom.jetι_mapL _ _

@[reassoc] lemma grab_act (D : Sheet C) {U : ZoneAt p}
    (l : (m.node p).Label a.val.face (gleam M a U)) :
    grab D a M ≫ D.act a (gleam M a U) =
      D.shadeJ a.val M (v p) U 0 ≫ grab D a M := by
  cases m
  · simp only [grab,Category.id_comp,Category.comp_id]
    exact D.act_spot_disc M a U l
  · exact (D.shadeJ_ι M (v p) U 0 a).symm

variable (S : Band b p M)

lemma tap_grab (h : b.Covers D a.val) :
    S.overture h.room _ ≫ S.concert h ≫ grab D a M = D.tap a M := by
  have e := S.overture_concert h
  rw [Sheet.trigger,Category.assoc] at e
  rw [Sheet.tap,Sheet.supply,NatTrans.comp_app]
  change _ = _ ≫ Node.jump _ (m.node p).glob_empty_le
  cases m
  · simp only [grab,Category.comp_id]
    erw [Node.jump_disc, ← cancel_mono ((tune p D a.val M).jetι 0),
      Category.assoc,e, Category.assoc,P4.Wide.locJet_ι]
    rfl
  · erw [Node.jump_laur]
    exact e
end Band

variable {δ δ' : T b.I p}

/-- A degree represented by a sheet enlargement inducing an iso. -/
structure Rise (b : Cabin C) (D : Sheet C) (a : Wheel C (m.node p)) (δ : T b.I p) where
  E : Sheet C
  le : D ≤ E
  iso (M : FAb) : IsIso (ride le (le_refl a) M)
  covers : b.Covers E a.val
  eq : δ = tick b p E

abbrev Rise.refl (h : b.Covers D a.val) : Rise b D a (tick b p D) :=
  ⟨D,le_rfl,fun M => by rw [ride_id]; infer_instance, h, rfl⟩

variable (w : Rise b D a δ) (w' : Rise b D a' δ')

abbrev Rise.go (M : FAb) := ride w.le (le_refl a) M

instance : IsIso (w.go M) := w.iso M

namespace Band

open Subobject
variable (S : Band b p M)

def sing : S.B.finish.obj (floor b p a.val) δ ⟶ slot D a M :=
  S.B.finish.up _ w.eq.le ≫ S.concert w.covers ≫ grab w.E a M ≫ inv (w.go M)

@[reassoc] lemma sing_go :
    S.sing w ≫ w.go M = S.B.finish.up _ w.eq.le ≫ S.concert w.covers ≫ grab w.E a M := by
  rw [sing]
  simp

lemma sing_entry (h : b.Covers D a.val) :
    S.overture h.room _ ≫ S.sing (.refl h) = D.tap a M := by
  have e := S.sing_go (Rise.refl h)
  rw [Ledger.up, Ledger.tr_id, Rise.go,ride_id] at e
  rw [Category.comp_id,Category.id_comp] at e
  rw [e]
  exact S.tap_grab h

lemma sing_map (f : End M) :
    S.sing w ≫ (D.V a).map f = (S.op f).finish.app _ _ ≫ S.sing w := by
  have e : (D.V a).map f ≫ w.go M = w.go M ≫ (w.E.V a).map f :=
    NatTrans.naturality _ _
  rw [← cancel_mono (w.go M),Category.assoc,e,S.sing_go_assoc,grab_map]
  rw [← Category.assoc (S.concert _),concert_op,Category.assoc,Ledger.Op.nat_assoc,
    Category.assoc,S.sing_go]

lemma sing_change (r : a ≤ a') (d : w.E ≤ w'.E) (e : δ ≤ δ') :
    S.sing w ≫ ride (le_refl D) r M =
      S.B.finish.tr (floor_le b p r) e ≫ S.sing w' := by
  have eq : ride (le_refl D) r M ≫ w'.go M = w.go M ≫ ride d r M := by rw [ride_ride,ride_ride]
  rw [← cancel_mono (w'.go M),Category.assoc,eq,sing_go_assoc,grab_ride,
    ← Category.assoc (S.concert _),S.concert_pass _ (.ofWheel d r) w'.covers,
    Category.assoc, Ledger.tr_comp_assoc, Category.assoc _ (S.sing w'),
    sing_go,Ledger.tr_comp_assoc]

lemma sing_up (y : Rise b D a δ') (d : w.E ≤ y.E) (e : δ ≤ δ') :
    S.B.finish.up _ e ≫ S.sing y = S.sing w := by
  have g := S.sing_change w y le_rfl d e
  rw [ride_id,Category.comp_id] at g
  exact g.symm

lemma sing_image :
    (imageSubobject (S.sing w)).push (w.go M) = imageSubobject (grab w.E a M) := by
  have : IsIso (S.B.finish.up (floor b p a.val) w.eq.le) :=
    S.B.finish.tr_iso _ _ le_rfl w.eq.ge
  have := S.concert_epi w.covers
  rw [← Subobject.image_comp,sing_go,image_comp_epi,image_comp_epi]

abbrev silent (P : Runs b.I p) (δ : T b.I p) (t : Spokes) :=
  ⨆ e ∈ harp b p t, S.B.finish.ideal P δ e


private lemma kerMono {X Y Z : Curr C} (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] :
    (fun h : X ⟶ Z => kernelSubobject h) (f ≫ g) = kernelSubobject f :=
  kernelSubobject_comp_mono _ _

lemma sing_kernel :
    kernelSubobject (S.sing w) = S.silent _ _ a.val := by
  rw [← kerMono _ (w.go M),sing_go]
  obtain ⟨F,d,i,h,rfl⟩ := w
  rw [Ledger.up,Ledger.tr_id, Category.id_comp, kerMono]
  exact S.concert_kernel h

lemma sing_act {U : ZoneAt p} (l : (m.node p).Label a.val.face (gleam M a U))
    {P : Runs b.I p} (r : floor b p a.val ≤ P) (g : Over (P.d (b.axis a.val.root)) U) :
    kernelSubobject (S.sing w ≫ D.act a (gleam M a U)) ≤
      (S.silent _ _ a.val).pull (S.B.finish.res r _) := by
  have e : D.act a (gleam M a U) ≫ w.go M = w.go M ≫ w.E.act a (gleam M a U) :=
    Sheet.act_move _ _ _ l
  rw [← kerMono _ (w.go M),Category.assoc,e,sing_go_assoc,grab_act _ l]
  obtain ⟨F,d,i,h,rfl⟩ := w
  rw [Ledger.up, Ledger.tr_id, Category.id_comp, ← Category.assoc,kerMono]
  refine S.listen h r g (fun k => ?_)
  have eq :
      (S.concert h ≫ F.shadeJ _ M _ U 0) ≫
          (tune p F a.val M).jetπ 0 k ≫ h.look M _ U 0 k =
        S.concert h ≫ (tune p F a.val M).jetπ 0 k ≫ h.look M _ U 0 k := by
    rw [Category.assoc,F.shadeJ_π_assoc,h.shade_look]
  rw [← eq,kernel_comp (S.concert h ≫ _)]
  exact kernel_le_pull ..

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
