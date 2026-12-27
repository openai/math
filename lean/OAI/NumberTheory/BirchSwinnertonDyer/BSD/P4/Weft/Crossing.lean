module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Portrait
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Jetty
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Theorem

/-!
# Following winding through the formal faces

Compute the first component of the quasi-isomorphism to the tail by
its singleton recipe; it gives a formula at a finite prefix, which
we then follow to the cutoff pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Rope Shore Log P5.Delta

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]

open P3.Paired SharedCat

set_option maxHeartbeats 25000

lemma single_initial : Relay.initial 1 = {0} := rfl

section

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}

section
variable {D : Type*} [Category* D] [Preadditive D] {L : Ledger k D} (p : Page L)

abbrev hand := p.rot (Desk.reference k) 1
abbrev fee := 𝟙 _ - hand p

variable {t : Track k} {S : Venue k}

/-- Send followed by evaluation at a singleton venue. -/
def knock (a : t.At {0} S) : L.seat (Desk.reference k) ⟶ L.star S :=
  L.send (t.ref_le {0} (L.deep S)) ≫ p.eval (a.ready le_rfl)

lemma knock_adjust (v : Wheel D) (h : Threaded p) (a : t.At {0} S) :
    knock (adjust v h) a = knock p a := by
  rw [knock, adjust_eval]
  rfl

lemma knock_map {D' : Type*} [Category* D'] [Preadditive D']
    (T : D ⥤ D') [T.Additive] (a : t.At {0} S) :
    knock (p.map T) a = T.map (knock p a) :=
  (T.map_comp ..).symm

end

abbrev spot (P : Config) := P.cell 0 1 first

variable {L : Ledger k C} (p : Page L)
  {P : Config} {X : Sys P C} {d : X.Laws}
  {t : Track k} (v : Beacon L t d.toLaws.system)

lemma shine
    {Y : Pair C ℤ} {l : Lines X Y.R}
    (hs : X.Split) (h : (program P).Realizes Y l)
    (s : Sums Y.R) (n : ℕ) (a : t.At {0} (t.place (spot P) n)) :
    ∃ q : P5.Delta.Model (fee p) ⟶ Y.complex' s, QuasiIso q ∧
      ∃ x, q.f 1 = x ≫ l.give 1 first ≫ (s 1).inr ∧
        x ≫ v.read (spot P) n = knock p a := by
  let F := Expansion.chosen d
  have z := program_correct F (Expansion.epic_of_split F hs)
  have pred := z.prediction h s
  obtain ⟨g,e⟩ := v.view F d.toLaws.subdivision
  obtain ⟨q,hq,r,-⟩ := faceQuasi p g
  let tap := F.select 1 ≫ F.probe 0 1 first
  refine ⟨q ≫ pred.projection, inferInstance, q.f 1 ≫ tap, ?_, ?_⟩
  · unfold tap
    rw [HomologicalComplex.comp_f, pred.projection_f_one z.sound,
      Category.assoc, Category.assoc]
  · have b := r 0 _ a (t.ref_le _ _)
    rw [e _ _ a single_initial] at b
    unfold tap
    rw [Category.assoc, Category.assoc]
    exact b

end

omit [HasLimitsOfSize.{0,0} C] in
lemma reroute {J : C} {a : J ⟶ J} (a' : J ⟶ J) (e : a = a')
    (Y : CochainComplex C ℤ) (f : J ⟶ Y.X 1)
    (d : ∀ i, Y.X i ⟶ Y.X (i+1)) (hd : ∀ i, Y.d i (i+1) = d i)
    (q : P5.Delta.Model a ⟶ Y) (hq : QuasiIso q) (hf : q.f 1 = f) :
    ∃ h, ∃ r : P5.Delta.Model a' ⟶ CochainComplex.of Y.X d h, QuasiIso r ∧ r.f 1 = f := by
  subst a'
  have h (i) : d i ≫ d (i+1) = 0 := by simp only [← hd, Y.d_comp_d]
  let z : Y ≅ CochainComplex.of Y.X d h :=
    HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) (by
      rintro i _ rfl
      rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, hd]
      exact CochainComplex.of_d Y.X d i)
  refine ⟨h,q ≫ z.hom,inferInstance,?_⟩
  rw [HomologicalComplex.comp_f, hf]
  exact Category.comp_id f

namespace Lamp

variable (s : Setting) (r : Soundings)

abbrev topStar (n) := (basin s (spot P₀)).B foot (rim n)

/-- Send the singleton star into its lane, spelling the interval
as `[d,e)`. -/
def pack (n) {d e : ℝ} (hd : d = foot) (he : e = rim n) :
    topStar s n ⟶ parcel s 1 d e :=
  hd.symm ▸ he.symm ▸ send s 1 first n

lemma pack_pay (T : Cash s ⥤ C) [T.Additive]
    (n) {d e : ℝ} (hd : d = foot) (he : e = rim n) :
    (routes s T).give 1 first ≫ pay s T 1 (hd.trans foot_eq) e =
      look T (spot P₀) n ≫ T.map (pack s n hd he) := by
  subst d e
  exact give_pay ..

lemma vip (n) : s.track.At {0} (s.track.place (spot P₀) n) :=
  s.track.here rfl _ _ single_initial

abbrev launch : topStar s (index s r 1) ⟶ thread s r 1 :=
  pack s _ foot_eq.symm (rim_level s r 1)

variable {s} (b : Lamp s)

abbrev J := b.rig.ledger.seat (Desk.reference s.k)
abbrev K := (bill s).obj b.J

abbrev rot : b.J ⟶ b.J := hand b.page
abbrev phi : b.K ⟶ b.K := (bill s).map b.rot

instance : IsIso b.phi := by
  change IsIso ((bill s).map _)
  infer_instance

def flash (n) : b.K ⟶ topStar s n :=
  knock b.glass (S := s.track.place (spot P₀) n) (vip s n)

def column : b.K ⟶ (terms s r 1).pt :=
  b.flash _ ≫ launch s r ≫ (terms s r 1).inr

variable {r} (h : brisk s r)

@[instance_reducible]
def portrait : Portrait (fun i => (terms s r i).pt) b.phi where
  d₀ := b.dry h
  d₁ := b.wet h
  column := b.column r

variable (T : Cash s ⥤ C) [T.Additive] (u : Wheel C)

abbrev card := adjust u (b.stretched T)

omit [HasLimitsOfSize.{0,0} C] in
lemma card_flash (n) :
    knock (b.card T u) (vip s n) = T.map (b.flash n) :=
  (knock_adjust _ u (b.stretched T) _).trans (knock_map ..)

omit [HasLimitsOfSize.{0,0} C] in
lemma card_fee :
    fee (b.card T u) = Portrait.charge b.phi T u := by
  change 𝟙 _ - T.map b.phi ≫ (u.atX _).rot 1 =
    T.map (𝟙 _) + T.map (-b.phi) ≫ (u.atX _).rot 1
  rw [T.map_id, T.map_neg, Preadditive.neg_comp, sub_eq_add_neg]

abbrev price : T.obj b.K ⟶ T.obj b.K := fee (b.card T u)

lemma lights (l : Sums (bundle s T)) (n) :
    ∃ q : P5.Delta.Model (b.price T u) ⟶ (b.wave T u).complex' l, QuasiIso q ∧
      ∃ x : T.obj b.K ⟶ (fleet s T).obj (spot P₀),
        q.f 1 = x ≫ (routes s T).give 1 first ≫ (l 1).inr ∧
        x ≫ look T (spot P₀) n = T.map (b.flash n) := by
  obtain ⟨q,hq,x,f,k⟩ := shine (b.card T u) (d := b.wave_laws T u)
    ((b.signals T).wind u) (b.wave_split T u) (b.wave_realizes T u) l n (vip s n)
  exact ⟨q,hq,x,f,k.trans (b.card_flash T u n)⟩

private lemma paints' (l : Sums (bundle s T)) :
    (b.portrait h).Paints T u := by
  obtain ⟨q,hq,x,f,k⟩ := b.lights T u l (index s r 1)
  have g : (routes s T).give 1 first ≫ bridge s r T 1 =
      look T (spot P₀) (index s r 1) ≫ T.map (launch s r) :=
    pack_pay s T _ foot_eq.symm (rim_level s r 1)
  refine reroute _ (b.card_fee T u) (b.pier h T u) (T.map (b.column r))
    ((b.portrait h).stroke T u) (b.pier_d h T u)
    (q ≫ b.landing h T u l) inferInstance ?_
  rw [HomologicalComplex.comp_f, f, Category.assoc, Category.assoc,
    b.landing_inr, ← Category.assoc ((routes s T).give 1 first), g, Category.assoc,
    ← Category.assoc x, k, column, T.map_comp, T.map_comp]

lemma paints : (b.portrait h).Paints T u :=
  b.paints' h T u (std _)

lemma poses : (b.portrait h).Poses :=
  fun H _ => b.paints h (Studio.record H) Studio.wheel

end Lamp

/-! ## Passing to polynomial specialization -/

private lemma zero_fiber {D E : Type*} [Category* D] [Preadditive D]
    [Category* E] [Abelian E] {R : ℤ → D} (s : Sums R)
    (P : Ink (fun i => (s i).pt))
    (h : ∀ i, IsNilpotent ((Blocks.ofD s P.d₀).p i - 𝟙 _ : End (R i)))
    (T : D ⥤ E) [T.Additive] :
    (P.complex T 0).Acyclic := by
  let X : Pair D ℤ := ⟨R, _, Blocks.isDiff_ofD s P.d₀ P.sq₀⟩
  have iso (i) : IsIso ((X.map T).blocks.p i) := by
    have : IsUnit (1 + ((show End (R i) from X.blocks.p i) - 1) : End (R i)) := (h i).isUnit_one_add
    rw [add_sub_cancel, isUnit_iff_isIso] at this
    exact T.map_isIso (X.blocks.p i)
  intro i
  refine ((X.map T).acyclic (fun i => (s i).image T) i).of_iso
    (HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) ?_)
  rintro j _ rfl
  rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, Pair.complex'_d,
    Ink.complex_d, Ink.step, NatTrans.app_zero, comp_zero, add_zero]
  exact ((congrArg T.map (Blocks.d_ofD s P.d₀ j)).symm.trans
    (X.blocks.map_d T s j))

universe v u

namespace Lamp

variable {s : Setting} {r : Soundings} (b : Lamp s) (h : brisk s r)

lemma dry_mild (i) :
    ((Blocks.ofD (terms s r) (b.dry h)).p i - 𝟙 _ :
      End (thread s r i)) ^ width s.k = 0 := by
  rw [dry, Blocks.ofD_d]
  exact b.mild h i

def windmill : Winder s r h b.phi where
  toGlide := (b.portrait h).glide (b.poses h)
  swatch := b.patch r
  integral_swatch := b.integral_patch r
  total := b.total h
  slice := b.slice h
  elastic := elastic h
  elastic₀ := b.elastic₀ h
  mild := ⟨_, b.dry_mild h⟩

theorem flows : (b.windmill h).Flows.{v,u} := by
  have := hasBinaryBiproducts_of_finite_biproducts (Cash s)
  change ((b.portrait h).glide (b.poses h)).Flows.{v,u}
  refine (b.portrait h).flows (b.poses h) (b.poses h) ?_
  intro H _
  exact zero_fiber (terms s r) ((b.portrait h).glide (b.poses h)).toInk
    (fun i => ⟨width s.k, b.dry_mild h i⟩) H

def weave : Bundle s r h where
  J := b.J
  φ := b.rot
  compass := b.compass
  w := b.windmill h

end Lamp

def lighthouse (s : Setting) : Lamp s :=
  ⟨(static s).2.some, (static s).1⟩

lemma weave_flows (s : Setting) (r : Soundings) (h : brisk s r) :
    ((lighthouse s).weave h).w.Flows.{v,u} := by
  change ((lighthouse s).windmill h).Flows.{v,u}
  exact (lighthouse s).flows h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
