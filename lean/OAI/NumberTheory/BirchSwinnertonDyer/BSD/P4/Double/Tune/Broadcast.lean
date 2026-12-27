module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune.Stage.Role
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Wider
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core.Seat

/-!
# Joint comparator

Stack the unary match with an identity and pass from wires to
the chord slots via a splitting. The matching property persists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Short Log Response

open scoped Cut

section
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E} {x : T} {y : U} {z : V}
variable {μ : BiAdd C D E} {τ : TMap₂ T U V}


omit [Abelian C] in
private lemma Quiet.naturality {F G : T ⥤ C} {q : Cut T} (n : F ⟶ G)
    {A : C} {f : A ⟶ F.obj x} (hf : Quiet F q f) :
    Quiet G q (f ≫ n.app x) := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨a ≫ n.app _, by rw [Category.assoc,Category.assoc,n.naturality]⟩

private lemma transfer (S : Stack μ τ X Y Z) {q : Cut U} {r : Cut V}
    (e : τ.toFun x y = z) (m : τ.lin₂ q = r) :
    Quiet (Γ Z) r (μ.map (𝟙 _) (QSlot.inc (Γ Y) q y) ≫ (S.land _ _ _ e).hom) := by
  have e' : τ.toFun x (y-q) = z-r := by rw [sub_eq_add_neg,τ.add₂,e,map_neg,m,sub_eq_add_neg]
  refine ⟨(S.land _ _ _ e').hom, ?_⟩
  have h := S.naturality_land e' e le_rfl (sub_le_self y q.2) (sub_le_self z r.2)
  rw [show homOfLE (le_refl x) = 𝟙 x from rfl,CategoryTheory.Functor.map_id] at h
  exact h.symm

private lemma stereo (S : Stack μ τ X Y Z) {q : Cut U} {r : Cut V}
    (e : τ.toFun x y = z)
    {A : D} {B : E}
    (a : μ.obj ((Γ X).obj x) A ≅ B)
    {f : (Γ Y).obj y ⟶ A} {v : A ⟶ (Γ Y).obj y} {w : B ⟶ (Γ Z).obj z}
    (sq : a.hom ≫ w = μ.map (𝟙 _) v ≫ (S.land _ _ _ e).hom)
    (hf : Quiet (Γ Y) q (𝟙 _ - f ≫ v))
    (m : τ.lin₂ q = r) :
    Quiet (Γ Z) r (𝟙 _ - ((S.land _ _ _ e).inv ≫ μ.map (𝟙 _) f ≫ a.hom) ≫ w) :=
  CoverM.stereo (μ.left _) a (S.land _ _ _ e) sq hf (transfer S e m)

end

open Note Core

private lemma castVote
    {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
    {x y : Note I} {f : WOp x.word y.word} (hf : Plays x y .glob (0 : STw p I) f)
    (S : Sense R p I) (ps) (u) :
    S.Vote ps u u f :=
  ⟨hf.paid.single.heard (hf.paid.avail.ready _) (by simp),
    add_le_of_nonpos_right hf.paid.fee⟩


private abbrev soloOp (c : ℝ) := WOp.cutoff plus () c (ce c)
private abbrev side (c : ℝ) : WOp (chime c).word (echo c).word :=
  ((WOp.id 1).reaxis Plus.fresh).tensor ((soloOp c).reaxis Plus.old)

private lemma sidePlay (c) (p) (k) :
    Plays (chime c) (echo c) k (0 : STw p Ax) (side c) :=
  (((Plays.id (x := (1 : Note Ax))).right (majors x c)).comp
    ((Plays.cutoff _ _ (lt_ce c).le).left 1)).relax (zero_add _).le


variable {R : Realization} [R.World] {α : Type} {b : Budget α}
variable {N : Model R} {W : α → AxBlock ℝ Ax} (P : Stage N b W)

namespace Stage

private lemma vote (p : Panel b Ax) :
    Vote R W p P.high P.high (w := P.part chime) (u := P.part echo)
      (fun i => side (P.c i)) :=
  ⟨fun _ => castVote (sidePlay ..) ..⟩

private abbrev rise := (P.vote .nil).arrow

private lemma voteRun : (P.vote P.panel).arrow = P.ceRun := by
  funext k
  let e := P.pit k
  show _ = play ((P.CE k).sat e.covers) (P.place k)
  rw [(P.CE k).sat_eq _ (sidePlay ..)]
  rfl


private abbrev Wires (u) := P.wire (P.part u)
private abbrev hush (k : Sonde R b W) {Z} (f : Z ⟶ P.Wires echo k) :=
  Quiet (Γ (k.sense.slot (P.part echo k.i) [])) (chordI k.p x (P.c k.i)) f

private lemma silence_enter (k : Sonde R b W) {Z} (f : Z ⟶ P.Wires echo k)
    (hf : P.hush k f) :
    P.silence k (f ≫ P.enter _ k) := by
  let h := (P.enterStripe.snd R W).on k (P.part echo k.i)
  change Quiet _ _ (f ≫ h.arrow)
  unfold QSlot.Step.arrow
  rw [h.hom_eq_res]
  let nat := Γmap (QSlot.res _ _ _ (QSlot.Step.self.mp h))
  change Quiet _ _ (f ≫ nat.app _)
  exact Quiet.naturality nat hf


private lemma of_wire (g : P.Wires echo ⟶ P.Wires chime)
    (lg : P.echoOK.ready.wireRig.Lift P.chimeOK.ready.wireRig g)
    (q : ∀ k, P.hush k (𝟙 _ - g k ≫ P.rise k)) :
    Nonempty P.Bridge := by
  obtain ⟨a,la,ha⟩ := P.echoOK.ready.lse_enter.exists_sec
  let f := a ≫ g ≫ P.enter _
  refine ⟨⟨f, la.comp (lg.comp P.chimeOK.ready.lse_enter.lift), fun k => ?_⟩⟩
  have sq : P.enter _ ≫ P.ceRun = P.rise ≫ P.enter _ := by
    rw [← P.voteRun]
    exact Vote.step ..
  have eq : 𝟙 _ - f ≫ P.ceRun = a ≫ (𝟙 _ - g ≫ P.rise) ≫ P.enter _ := by
    rw [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,ha]
    unfold f
    rw [Category.assoc,Category.assoc,sq,Category.assoc g]
  change P.silence k ((𝟙 _ - f ≫ P.ceRun : P.stage echo ⟶ _) k)
  rw [eq]
  exact (P.silence_enter k _ (q k)).pre _


structure Duo (_ : Stage N b W) where
  A : α → AxBlock ℝ Unit
  Y : α → AxBlock ℝ Unit
  pad : Foyer Y A W
  axes (i) : N.Allows (A i)
  axesY (i) : N.Allows (Y i)

namespace Duo

variable {P} (d : P.Duo)

abbrev left : α → Wrd Unit := fun _ => 1

def solo : P.main.Run b d.A := ⟨⟨P.light,d.axes⟩, P.c⟩

private abbrev l (_ : P.Duo) : OTb b Unit := iheft () (P.c.times P.t.v)

private lemma dir : Germ.Direct N.catalog b d.Y left :=
  ⟨ModelPlan.Valid.one b d.axesY⟩

private lemma paired : Paired d.l .nil d.solo.width .nil P.high .nil :=
  ⟨Panel.safe_nil,Panel.safe_nil,Panel.safe_nil,by rw [l,iheft_eq,knot_heft]; rfl,by simp [Seamless]⟩


private abbrev ten := Seen.tensor (R := R) (b := b) (Paired.fork d.pad)
private abbrev leftRig := d.dir.wire d.l

private abbrev cStack :
    d.ten.obj (Germ.Wire R d.Y left d.l) (Germ.Wire R d.A d.solo.C d.solo.width) ≅
      P.Wires chime :=
  d.paired.iso R d.pad left d.solo.C

private abbrev eStack :
    d.ten.obj (Germ.Wire R d.Y left d.l) (Germ.Wire R d.A d.solo.E d.solo.width) ≅
      P.Wires echo :=
  d.paired.iso R d.pad left d.solo.E

variable (m : d.solo.Match)

private def g : P.Wires echo ⟶ P.Wires chime :=
  d.eStack.inv ≫ d.ten.map (𝟙 _) m.g ≫ d.cStack.hom


private lemma lift :
    P.echoOK.ready.wireRig.Lift P.chimeOK.ready.wireRig (d.g m) :=
  (d.paired.dry N.catalog d.pad d.dir.slot d.solo.dirE.slot P.echoOK.ready.wireSlot).inv.comp
    (((d.leftRig.lift_id).tensor _ m.lift).comp
      (d.paired.dry N.catalog d.pad d.dir.slot d.solo.dirC.slot P.chimeOK.ready.wireSlot).hom)

private lemma rawVote : Vote R d.A .nil d.solo.width d.solo.width
    (w := d.solo.C) (u := d.solo.E) (fun i => soloOp (P.c i)) :=
  ⟨fun _ => castVote (Plays.cutoff .glob _ (lt_ce _).le) ..⟩

private lemma compat :
    d.cStack.hom ≫ P.rise =
      d.ten.map (𝟙 _) d.rawVote.arrow ≫ d.eStack.hom := by
  have a : Vote R d.Y .nil d.l d.l (fun i => WOp.id (left i)) := .id le_rfl
  have e := d.paired.vote d.pad d.paired a d.rawVote (P.vote _)
  rw [a.arrow_id le_rfl,Step.arrow_id] at e
  exact e


private lemma hushed (k : Sonde R b W) :
    P.hush k (𝟙 _ - d.g m k ≫ P.rise k) := by
  let t := k.withBlock d.A
  let j := d.paired.joint d.pad k
  let a := d.paired.deg_here d.Y d.A k
  let C := j.iso a 1 (d.solo.C k.i)
  refine stereo (j.lift 1 _) a C (f := m.g t) (v := d.solo.ce t) (w := P.rise k)
    (congrFun d.compat k) (m.match_mod t) ?_
  simp [chordI]
  exact LegTwist.extend_oneLeg Plus.old () _

lemma bridge (d : P.Duo) (m : d.solo.Match) : Nonempty P.Bridge :=
  P.of_wire _ (d.lift m) (d.hushed m)

end Duo
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
