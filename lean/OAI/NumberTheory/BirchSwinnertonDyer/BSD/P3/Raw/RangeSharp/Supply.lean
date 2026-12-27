module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Flood

/-!
# One place supplies principal parts

On the top star of our scheme. Laurent inputs producing an arbitrary
principal part can be chosen so that, after the test, they only
contribute from a single prescribed place. This gives surjectivity
from that Laurent term and simultaneous meromorphic surjectivity onto
the summation kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

open P4

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {C : Context} (A : Atlas K S) (p : A.Partitions)
    (D : Sheet C) (N : FRep (GalS K S)) (a : Wheel C (.glob S))

abbrev Ls (w : SPlace K S) :=
  (A.L N w.val).transport.split (D.venue _) (a.up (Node.toLaur S _))

abbrev Ys := (A.M N).transport.split (D.venueY _) a

abbrev Ds (v : SPlace ℚ S) := (A.M N).transport.split (D.localVenue v) a

variable {A}

section
variable (v : SPlace ℚ S)

abbrev Above := {w // p.dest w = v}

abbrev pull (w : Above p v) :=
  (eqToHom (congrArg (A.sheetDock D N) w.property.symm) ≫ p.sheetPick D N w.val).app a

abbrev Lq (w : SPlace K S) :=
  (Ls A D N a w).ι ≫ (D.quot a (p.dest w)).app N.ab

lemma dock_pick (w) :
    (Ds A D N a (p.dest w)).π ≫ (p.sheetPick D N w).app a =
      (Ls A D N a w).π := by
  refine ((A.locRoute_matched N w.val).π_app
    ((D.venue (.laur _)).widenFlow (Node.toLaur S _)) a).trans ?_
  rw [A.locRoute_ab,CategoryTheory.Functor.map_id,Category.id_comp]
  exact Category.id_comp _

abbrev sector (w : Above p v) := (A.laur w.val.val).marker a.val.face N.ab

lemma raw_pick (w) :
    (Ds A D N a v).π ≫ pull p D N a v w ≫ Lq p D N a w.val =
      (D.venue (.laur v.val)).act (a.up (Node.toLaur S _)) (sector p N a v w) ≫
        (D.quot a v).app N.ab := by
  rcases w with ⟨w,rfl⟩
  rw [pull,Lq,eqToHom_refl,Category.id_comp,← Category.assoc,dock_pick,
    IdemSplit.π_ι_assoc,Seat.projector_station]

lemma sector_label (w) :
    (Node.laur v.val).Label a.val.face (sector p N a v w) := by
  rcases w with ⟨w,rfl⟩
  exact Seat.label_marker _ _ _

variable [Fintype (Above p v)]

lemma sum_sector (x : Paint) :
    ∑ w, sector p N a v w x = A.glob.marker a.val.face N.ab x := by
  by_cases h : A.glob.Hit a.val.face x
  · obtain ⟨w,hw,u⟩ := p.partition v a.val.nonempty x h
    rw [Seat.marker_hit _ h,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
    · exact Seat.marker_hit _ hw
    · exact fun i _ n => Seat.marker_miss _ (fun e => n (u i e))
  · rw [Seat.marker_miss _ h]
    exact Finset.sum_eq_zero fun i _ =>
      Seat.marker_miss _ (fun e => h ((A.locChange _).hit e))

lemma sum_Lq :
    ∑ w, pull p D N a v w ≫ Lq p D N a w.val =
      (A.ofDock D N v).app a ≫ (Ys A D N a).ι := by
  rw [← cancel_epi (Ds A D N a v).π,Preadditive.comp_sum,
    Atlas.ofDock, Transport.flow_ι,IdemSplit.π_ι_assoc]
  simp_rw [raw_pick]
  rw [Seat.projector_station, ← Preadditive.sum_comp, ← (D.venue _).act_sum (a.up (Node.toLaur ..)) (f:=sector p N a v) (fun w _ => sector_label p N a v w)]
  simp_rw [sum_sector]

end

lemma individual (w : SPlace K S) :
    (p.systemQuot D N w).app a ≫ (Ys A D N a).ι = Lq p D N a w := by
  let := Fintype.ofFinite (Above p (p.dest w))
  rw [Atlas.Partitions.systemQuot,NatTrans.comp_app,Category.assoc,
    ← sum_Lq p,Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem (⟨w,rfl⟩ : Above p _) (Finset.mem_univ _)]
  · rw [pull,eqToHom_refl,Category.id_comp,← Category.assoc,← NatTrans.comp_app,
      SplitsOver.incl_proj,NatTrans.id_app,Category.id_comp]
  · intro i _ h
    rw [pull,← Category.assoc,← NatTrans.comp_app,
      (p.sheetSplit D N _).incl_proj_ne h.symm]
    exact zero_comp

section
variable {Z : Curr C} (x : ∀ v, Z ⟶ (BeamBand D a N.ab v).L)

abbrev here (w : SPlace K S) := x (p.dest w) ≫ (Ls A D N a w).π

lemma here_pull (v) (w) :
    x v ≫ (Ds A D N a v).π ≫ pull p D N a v w = here p D N a x w.val := by
  rcases w with ⟨w,rfl⟩
  rw [pull,eqToHom_refl,Category.id_comp,dock_pick]

lemma total [Fintype (SPlace K S)] [Fintype (SPlace ℚ S)] :
    ∑ w, here p D N a x w ≫ (p.systemQuot D N w).app a =
      (∑ v, x v ≫ (D.quot a v).app N.ab) ≫ (Ys A D N a).π := by
  classical
  rw [← Fintype.sum_fiberwise p.dest,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← cancel_mono (Ys A D N a).ι,Preadditive.sum_comp]
  trans x v ≫ (Ds A D N a v).π ≫
      ∑ w, pull p D N a v w ≫ Lq p D N a w.val
  · rw [Preadditive.comp_sum,Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Category.assoc,individual,← here_pull p D N a x v w,Category.assoc,Category.assoc]
  · rw [sum_Lq,Atlas.ofDock,Transport.π_flow_assoc,Category.assoc,Category.assoc]

end

lemma single_hit (x : Paint) (i : ℝ) : A.glob.Hit {i} x :=
  Seat.hit_iff.mpr ⟨_, trivial, show ∀ j ∈ ({i} : Finset ℝ), x j * (x i)⁻¹ ∈ _ from by simp⟩

include p in
lemma apart {w w' : SPlace K S} (n : w ≠ w') (h : p.dest w = p.dest w')
    (x : Paint) (i : ℝ) (g : (A.laur w.val).Hit {i} x)
    (g' : (A.laur w'.val).Hit {i} x) : False :=
  n (congrArg Subtype.val ((p.partition _ (Finset.singleton_nonempty _) x
    (single_hit x i)).unique (y₁:=⟨w,h⟩) (y₂:=⟨w',rfl⟩) g g'))

variable (full : ∀ x, Good a.val x → A.glob.Hit a.val.face x)
include p full

lemma all_hit (w : SPlace K S) (x : Paint) (hx : Good a.val x)
    (g : (A.laur w.val).Hit {a.val.root} x) :
    (A.laur w.val).Hit a.val.face x := by
  obtain ⟨⟨w',h⟩,g',-⟩ := p.partition (p.dest w) a.val.nonempty x (full x hx)
  have : w' = w := by
    by_contra n
    exact apart p n h x _ (g'.mono (by simpa using a.val.root_mem)) g
  subst w'
  exact g'

omit p full in
lemma separated [Fintype (SPlace ℚ S)] {Z : Curr C} {x : ∀ v, Z ⟶ (BeamBand D a N.ab v).L}
    {t v U} (s : Springs D a N.ab t v U x) (v') (V : Zones v'.val)
    (apart : v'=v → ∀ g, sky v'.val g ∈ V → sky v.val g ∈ U → False) :
    Deep _ t (x v' ≫ (D.eye a.val N.ab v'.val V).mapL) := by
  by_cases e : v' = v
  · subst v'
    apply s.sep
    intro B BV BU z hz
    obtain ⟨g,rfl⟩ := sky_surjective _ z
    exact (apart rfl g (BV hz) (BU hz)).elim
  exact (s.off _ e).to ((D.eye_fits _ _ _ _).refl _)

abbrev ofJet (w : SPlace K S) (k : ℝ) :=
  (BeamBand D a N.ab (p.dest w)).jetι k ≫ (Ls A D N a w).π

lemma feed [Fintype (SPlace K S)] {Q : Curr C} {q : (D.Y a).obj N.ab ⟶ Q}
    (read : Reads D a N.ab q) (i : SPlace K S) :
    ∃ Z, ∃ y : ∀ w : SPlace K S, Z ⟶ (A.localSystem D N w.val).obj a,
      Epi (∑ w, y w ≫ (p.systemQuot D N w).app a) ∧
      (∀ w, w ≠ i → y w ≫ (p.systemQuot D N w).app a ≫ (Ys A D N a).ι ≫ q = 0) ∧
      (∀ w, ∃ k b, b ≫ ofJet p D N a w k = y w) := by
  let := Fintype.ofFinite (SPlace ℚ S)
  obtain ⟨t,ht⟩ := read
  obtain ⟨U,hU⟩ := signal (A.L N i.val) a.val.root
  obtain ⟨Z,x,s⟩ := zoneSprings D a N.ab t (p.dest i) hU.exists_mem
  refine ⟨Z,here p D N a x, ?_, fun w n => ?_, fun w => ?_⟩
  · rw [total]
    have := s.epi
    infer_instance
  · obtain ⟨V,hV⟩ := signal (A.L N w.val) a.val.root
    have eye := hV.eye (a:=a.up (Node.toLaur ..)) (all_hit p a full w) D
    obtain ⟨b,hb⟩ := separated D N a s (p.dest w) V
      (fun e g hw hi => apart p n e (fun _ => g) _ ((hV.hit _).mp hw) ((hU.hit _).mp hi))
    rw [← Category.assoc ((p.systemQuot ..).app _),individual,Lq,here,Category.assoc,
      Category.assoc,IdemSplit.π_ι_assoc,eye,← Category.assoc,← hb,Category.assoc,ht,comp_zero]
  · obtain ⟨k,b,hb⟩ := s.bounded (p.dest w)
    exact ⟨k,b,by rw [ofJet,← Category.assoc,hb]⟩

omit p full

variable {J : Finset ℝ} {m : Canvas J}
  (w : Fits m (.glob S) C.model.axes)

lemma full_of_plain (h : Plain (A.M N) m) (x : Paint) (hx : Good w.sun.val x) :
    A.glob.Hit w.sun.val.face x :=
  (h _ x hx).hit w.sun.val.root_mem (single_hit _ _)

lemma full_top (h : Plain (A.M N) m) :
    Epi (Ys A D N w.sun).ι := by
  apply epi_of_epi_fac (h:=𝟙 _) (f:=(Ys A D N w.sun).π)
  rw [IdemSplit.π_ι,Seat.projector_station]
  rw [(D.venueY S).act_ext w.sun (A.glob.label_marker _ _) (.const (𝟙 _)),Venue.act_const,
    CategoryTheory.Functor.map_id]
  exact fun x hx => Seat.marker_hit _ (full_of_plain N w h _ hx)

include p

theorem supply [Fintype (SPlace K S)] [Nontrivial N.ab.obj]
    {v} (wind : Windfall D w v) (h : Plain (A.M N) m) (R : ℝ) :
    ∃ (Q : Curr C) (_ : elen Q ≠ ∞) (_ : R < (elen Q).toReal)
      (q : ((A.M N).systemY D).obj w.sun ⟶ Q),
      Test w ((A.M N).systemY D) q ∧ Epi q ∧
      Seeded (L:=fun i : SPlace K S => (A.localSystem D N i.val).obj w.sun)
        (fun i => (p.systemQuot D N i).app w.sun) q := by
  obtain ⟨Q,q,e,read,-,fin,len,test⟩ := wind.probe D N.ab R
  have := full_top D N w h
  refine ⟨Q,fin,len,(Ys A D N w.sun).ι ≫ q, h.test (w:=w) (D.venueY S) test, inferInstance, ?_⟩
  intro i
  obtain ⟨Z,y,ep,z,_⟩ := feed p D N _ (full_of_plain N w h) read i
  exact ⟨Z,y,ep,z⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
