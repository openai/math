module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Supply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Principal

/-!
# The same star quotients for formal interiors

Descend through bounded parts. All our tests read only finite-depth
intervals. And the inputs in the supply lemma are bounded.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open Formal

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian B]
  {F : A ⥤ B}
  {X Y Q Z : A} {t : FTag (F.obj X)} {u : FTag (F.obj Y)}

abbrev Kills (t : FTag (F.obj X)) (p : X ⟶ Q) := t.ka ≫ F.map p = 0

lemma Kills.comp {p : Y ⟶ Q} (z : Kills u p) {f} (m : t.Maps u (F.map f)) :
    Kills t (f ≫ p) := by
  rw [Kills,F.map_comp,← Category.assoc,← m.ka,Category.assoc,z,comp_zero]

abbrev Funded (t : FTag (F.obj X)) (g : Z ⟶ X) := Feeds t.ba (F.map g)

lemma funded_iso (t : FTag (F.obj X)) (e : IsIso t.ba) (g : Z ⟶ X) : Funded t g :=
  ⟨F.map g ≫ inv t.ba, by simp⟩

lemma Funded.comp {p : Z ⟶ X} (z : Funded t p) {g} (m : t.Maps u (F.map g)) :
    Funded u (p ≫ g) := by
  obtain ⟨b,h⟩ := z
  exact ⟨b ≫ m.b, by rw [Category.assoc,m.ba,← Category.assoc,h,F.map_comp]⟩

lemma Funded.pre {p : Z ⟶ X} (z : Funded t p) (g : Q ⟶ Z) :
    Funded t (g ≫ p) := by
  obtain ⟨b,h⟩ := z
  exact ⟨F.map g ≫ b, by rw [Category.assoc,h,F.map_comp]⟩

def Tracks (t : FTag (F.obj X)) (p : X ⟶ Q) (r : t.f ⟶ F.obj Q) : Prop :=
  t.bf ≫ r = t.ba ≫ F.map p

variable [F.PreservesEpimorphisms]

lemma Tracks.epi {p : X ⟶ Q} {r} (h : Tracks t p r) {g : Z ⟶ X} (b : Funded t g)
    (e : Epi (g ≫ p)) : Epi r := by
  obtain ⟨b,hb⟩ := b
  exact epi_of_epi_fac (f:=b ≫ t.bf) (h:=F.map (g ≫ p))
    (by rw [Category.assoc,h,← Category.assoc,hb,F.map_comp])

variable [Abelian A] [F.Additive]

lemma Tracks.seeded {p : X ⟶ Q} {r} (h : Tracks t p r)
    {I : Type*} [Fintype I] {L : I → A}
    (s : ∀ i, FTag (F.obj (L i))) (g : ∀ i, L i ⟶ X)
    (d : ∀ i c, (s i).child c ⟶ t.child c)
    (m : ∀ i, (s i).Relates t (F.map (g i)) (d i))
    (feed : ∀ j, ∃ (W : A) (y : ∀ i, W ⟶ L i),
      Epi (∑ i, y i ≫ g i) ∧
      (∀ i, i ≠ j → y i ≫ g i ≫ p = 0) ∧
      (∀ i, Funded (s i) (y i))) :
    Seeded (fun i => d i .f) r := by
  intro j
  obtain ⟨W,y,e,z,lift⟩ := feed j
  choose b hb using lift
  have eb : Epi (∑ i, b i ≫ d i .b) := by
    have v : (∑ i, b i ≫ d i .b) ≫ t.ba = F.map (∑ i, y i ≫ g i) := by
      rw [Preadditive.sum_comp,F.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc,(m i).ba,← Category.assoc,hb,F.map_comp]
    have := epi_of_epi_fac v
    have : IsIso t.ba := isIso_of_mono_of_epi _
    rw [← Category.comp_id (∑ i, _), ← IsIso.hom_inv_id t.ba,← Category.assoc,v]
    infer_instance
  refine ⟨F.obj W, fun i => b i ≫ (s i).bf, ?_, fun i n => ?_⟩
  · have v (i) : (b i ≫ (s i).bf) ≫ d i .f = (b i ≫ d i .b) ≫ t.bf := by
      rw [Category.assoc,(m i).bf,Category.assoc]
    simp_rw [v]
    rw [← Preadditive.sum_comp]
    infer_instance
  · rw [Category.assoc,← Category.assoc (s i).bf,(m i).bf,Category.assoc,h,
      ← Category.assoc (d i .b),(m i).ba,Category.assoc,← Category.assoc,
      hb,← F.map_comp (g i),← F.map_comp,z i n,F.map_zero]

omit [F.PreservesEpimorphisms] in
lemma Test.descend {J : Finset ℝ} {m : Canvas J} {n : Node} {L : Set ℝ}
    {w : Fits m n L} {X : n.Site L ⥤ A} {p : X.obj w.sun ⟶ Q}
    (test : Test w X p) (s : Tags F X) (z : Kills (F:=F) (s.app w.sun) p) :
    ∃ r, Test w (s.child .f) r ∧ Tracks (F:=F) (s.app w.sun) p r := by
  let u := (s.app w.sun).ba ≫ F.map p
  have e : _ ≫ u = 0 := (Category.assoc (s.app w.sun).kb _ _).symm.trans z
  have h := (s.app w.sun).ses.g_desc u e
  refine ⟨_, fun i => ?_,h⟩
  rw [← cancel_epi (s.app (w.moon i)).bf, comp_zero]
  have := s.bf.naturality (w.arr i)
  rw [← Category.assoc, ← this,Category.assoc,h]
  unfold u
  rw [← Category.assoc,s.ba.naturality,Functor.comp_map,Category.assoc]
  erw [← F.map_comp,test,F.map_zero,comp_zero]

end

variable {C : P4.Context} {S : Finset Nat.Primes} {J : Finset ℝ}
    {D : Sheet C}

section

variable {a : Wheel C (.glob S)} {M : FAb} {Q : Curr C} {p : (D.Y a).obj M ⟶ Q}

lemma Reads.kill (h : Reads D a M p) :
    Kills (D.tagY a M) p := by
  obtain ⟨t, h⟩ := h
  refine (D.principalSES_child a M .k).hom_ext fun v => ?_
  change (D.quot_maps a v M).k ≫ _ = _
  obtain ⟨q, e⟩ := (D.k_laur (a.up (Node.toLaur S v.val)) M _).mp
    ⟨𝟙 _, Category.id_comp _⟩ t
  rw [← Category.assoc, FTag.Maps.ka, ← e, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, h, Functor.map_zero, comp_zero, comp_zero]

end

variable (D)

lemma laur_funded {v} (X : Station (.laur v)) (a : Wheel C (.laur v)) (k : ℝ) :
    Funded (F:=incl C) ((X.systemTag D).app a)
      (((D.wide a.val X.A).band v).jetι k ≫ (X.transport.split (D.venue _) a).π) := by
  refine Funded.comp ?_ (X.split_π_relates D a).maps
  exact (((desk C).per (D.wide a.val X.A)).laur_b v _).mpr ⟨k,_,Category.id_comp _⟩

lemma disc_funded {p} (X : Station (.disc p)) (a : Wheel C (.disc p)) :
    Funded (F:=incl C) ((X.systemTag D).app a) (X.transport.split (D.venue _) a).π := by
  rw [← Category.id_comp (X.transport.split _ _).π]
  refine Funded.comp ?_ (X.split_π_relates D a).maps
  exact funded_iso _ (((desk C).per (D.wide a.val X.A)).jet_b _ 0) _

variable {m : Canvas J}
  (w : Fits m (.glob S) C.model.axes)

lemma kills_into {n} (X : Station n) (z : Fits m n C.model.axes)
    (v : SPlace ℚ S) (h : n ≤ .laur v.val)
    {Q} {p : (D.Y w.sun).obj X.A ⟶ Q} (r : Reads D w.sun X.A p) :
    Kills (F:=incl C) ((X.systemTag D).app z.sun) (into D X w z v h ≫ p) := by
  rw [into,Category.assoc,Category.assoc]
  exact ((r.kill.comp (D.quot_maps w.sun v X.A)).comp (move_maps ..)).comp
    (X.split_ι_relates D _).maps

lemma frich_laur (v : SPlace ℚ S)
    (X : Station (.laur v.val)) (z : Fits m (.laur v.val) C.model.axes)
    [Nontrivial X.A.obj] {v'} (wind : Windfall D w v') (hf : Plain X m) :
    Rich (incl C) z (X.systemC .f D) := by
  intro R
  obtain ⟨Q,q,fin,len,read,test,k,e⟩ := receipt D w v X z wind hf R
  obtain ⟨p,t,h⟩ := test.descend (X.systemTag D) (kills_into D w X z v _ read)
  exact ⟨Q,fin,len,p,t,h.epi (laur_funded D X _ k) e⟩

lemma frich_disc {p} (hp : p ∈ S)
    (X : Station (.disc p)) (z : Fits m (.disc p) C.model.axes)
    (full : X.seat.full) [Nontrivial X.A.obj]
    (wind : Windfall D w (SPlace.rat p hp)) (hf : Plain X m) :
    Rich (incl C) z (X.systemC .f D) := by
  intro R
  obtain ⟨Q,q,fin,len,read,test,e⟩ := stampDisc D w hp X z full wind hf R
  obtain ⟨p,t,h⟩ := test.descend (X.systemTag D) (kills_into D w X z _ _ read)
  exact ⟨Q,fin,len,p,t,h.epi (disc_funded D X _) e⟩

theorem fsupply {K : Type} [Field K] [NumberField K] [Places K]
    {A : Atlas K S} (p : A.Partitions) (N : FRep (GalS K S))
    [Fintype (SPlace K S)] [Nontrivial N.ab.obj]
    {v} (wind : Windfall D w v) (h : Plain (A.M N) m) (R : ℝ) :
    ∃ (Q : Curr C) (_ : elen Q ≠ ∞) (_ : R < (elen Q).toReal)
      (r : ((A.M N).systemYC .f D).obj w.sun ⟶ (incl C).obj Q),
      Test w ((A.M N).systemYC .f D) r ∧ Epi r ∧
      Seeded (L:=fun i : SPlace K S => (A.localSystemC .f D N i.val).obj w.sun)
        (fun i => (p.systemQuotC .f D N i).app w.sun) r := by
  obtain ⟨Q,q,e,read,-,fin,len,test⟩ := wind.probe D N.ab R
  have := full_top D N w h
  let X := A.M N
  let T := X.systemYTag D
  have t : Test w (X.systemY D) ((Ys A D N w.sun).ι ≫ q) :=
    h.test (D.venueY S) test
  obtain ⟨r,u,g⟩ := t.descend T (read.kill.comp (X.splitY_ι_relates D w.sun).maps)
  refine ⟨Q,fin,len,r,u,?_,?_⟩
  · have : IsIso T.ba := X.isIso_systemYTag_ba D
    exact g.epi (funded_iso (F:=incl C) (T.app w.sun)
      (inferInstanceAs (IsIso (((evaluation _ _).obj w.sun).map T.ba))) (𝟙 _)) (by infer_instance)
  · refine g.seeded (L:=fun i : SPlace K S => (A.localSystem D N i.val).obj w.sun)
      (fun i => (A.localSystemTag D N i.val).app w.sun)
      (fun i => (p.systemQuot D N i).app w.sun)
      (fun i c => (p.systemQuotC c D N i).app w.sun)
      (fun i => (p.systemQuot_relates D N i).app w.sun) ?_
    intro i
    obtain ⟨Z,y,ep,z,lift⟩ := feed p D N _ (full_of_plain N w h) read i
    refine ⟨Z,y,ep,z, fun j => ?_⟩
    obtain ⟨k,b,hb⟩ := lift j
    rw [← hb]
    exact (laur_funded D (A.L N j.val) (Wheel.up w.sun (Node.toLaur ..)) k).pre b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
