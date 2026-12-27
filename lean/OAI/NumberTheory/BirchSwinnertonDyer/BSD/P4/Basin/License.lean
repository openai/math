module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers.Sounding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoomTariff

/-! # Exact license for realized coefficient sequences -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Limits Preadditive Category
open Wide Rec Scribe Shore SharedCat Headers

variable (B : Basin) {X Y Z : Primary}

@[instance_reducible]
def cruise (X : Primary) : Voyage B.R :=
  ⟨B.lane X,_,B.fair_lane X⟩

@[instance_reducible]
def stamp (f : X ⟶ Y) : Manifest (B.cruise X) (B.cruise Y) where
  f := B.laneCoeff f
  pay i := (B.fits_hubCoeff D₀ f i).pays_zero
  bill := B.R.W.extend_rembed.toRTransport.rwt
    (LaneRig.rate_betti B f LaneRig.reference)
  rate t a := B.R.W.extend_rembed.toRTransport.rwt
    (LaneRig.rate_sectionMap B f LaneRig.reference a.tidy
      (fun i => (B.fits_hubCoeff D₀ f i).pays_zero t _))

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma licensed (h : Coeff.Designated f.hom g.hom) :
    Steady (B.stamp f) (B.stamp g) where
  bank := by
    obtain ⟨s,r,p⟩ := LaneRig.split_betti B f g h LaneRig.reference
    exact ⟨Billed.split _ _ (fun i => (s i).map (fog B.R))
      (B.R.W.extend_rembed.toRTransport.rwt r)
      (B.R.W.extend_rembed.toRTransport.rwt p)⟩
  port t a := by
    obtain ⟨s,r,p⟩ := LaneRig.split_sectionMap B f g h LaneRig.reference a.tidy
      (fun i => (B.stamp f).pay i t _)
      (fun i => (B.stamp g).pay i t _)
    exact ⟨Billed.split _ _ (fun i => (s i).map (fog B.R))
      (B.R.W.extend_rembed.toRTransport.rwt r)
      (B.R.W.extend_rembed.toRTransport.rwt p)⟩

variable {C : Type*} [Category* C] [Abelian C] (J : Fog B.R ⥤ C) [J.Additive]

abbrev laneHeads (s : Finset Nat.Primes) (p : Profile) (f : X ⟶ Y) (i : ℤ) :
    (B.lane X i).heads J s (p i) ⟶ (B.lane Y i).heads J s (p i) :=
  topMap (Restrict.ranges J s) (B.laneCoeff_in f i).restrict
    (fun v => (((B.fits_hubCoeff D₀ f i).pays_zero 0 (p i)).spends v).reel J)

variable {s : Finset Nat.Primes}

lemma ses_heads {p : Profile} (d : Profile.Tidy p) (m : ∀ i, Support s (p i))
    (h : Coeff.Designated f.hom g.hom) (i : ℤ) :
    IsSES (B.laneHeads J s p f i) (B.laneHeads J s p g i) :=
  ((B.licensed h).tops J (S:=s) ⟨p,d,m⟩ i).ses.isSES

lemma ses_waters (h : Coeff.Designated f.hom g.hom) (i : ℤ) :
    IsSES ((Restrict.waters J s).map (B.laneCoeff_in f i).restrict)
      ((Restrict.waters J s).map (B.laneCoeff_in g i).restrict) :=
  ((B.licensed h).waters J s i).ses.isSES

lemma ses_mirror (h : Coeff.Designated f.hom g.hom) (i : ℤ) :
    IsSES ((Restrict.mirror J s).map (B.laneCoeff_in f i).restrict)
      ((Restrict.mirror J s).map (B.laneCoeff_in g i).restrict) :=
  ((B.licensed h).mirror J s i).ses.isSES

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
