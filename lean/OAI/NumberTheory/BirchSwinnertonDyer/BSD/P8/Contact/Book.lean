module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Ratio

/-!
# The model and its frames at the marked points

We collect into a Book the generic comparison and the incidence
frames for a sealed elliptic pairing. A Mark is an integral smooth
affine point. For any two marks we specify the rational frame h,
using t to regularize at a collision (equal marks).
The local calculation needs us to keep track of this frame on
base change. We isolate the base-change bookkeeping by saying
what it means to read the Book over another field. This lets us
change arbitrarily between markings ℤ → K; for instance, when
applying an unramified criterion with an integral model we can
use the marking that factors through the integer ring.

We make the entry available over any field extension of ℚ,
including the recipe in terms of frame sums and the interpretation
on the cubic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {V : WeierstrassCurve ℤ} {S T K : Type}
variable [CommRing S] [CommRing T] [Field K]
variable {E : EC ℚ} {P : Biext E.toGS E.toGS}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

structure Book (V : WeierstrassCurve ℤ) (E : EC ℚ) (P : Biext E.toGS E.toGS) where
  sealed : EC.Seal E P
  iso : (sm V).bc (algebraMap ℤ ℚ) ≅ E.toGS
  Q : Scroll V
  M : (Q.bc (algebraMap ℤ ℚ)).Morphism P iso.hom iso.hom

theorem exists_book (s : EC.Seal E P) (i : (sm V).bc (algebraMap ℤ ℚ) ≅ E.toGS) :
    ∃ B : Book V E P, B.iso = i := by
  obtain ⟨Q,⟨F⟩⟩ := exists_scroll s i
  exact ⟨⟨s,i,Q,F⟩,rfl⟩

structure Mark (V : WeierstrassCurve ℤ) where
  point : (sm V).pts ℤ
  smooth : Aff point

namespace Mark

variable (y z : Mark V) {a : ℤ →+* S} {b : ℤ →+* T}

def «over» (a : ℤ →+* S) : (sm V).pt a := (sm V).map a rfl y.point

abbrev pt (S : Type) [CommRing S] : (sm V).pts S := y.over (algebraMap ℤ S)

lemma aff (a : ℤ →+* S) : Aff (y.over a) := y.smooth.map _ _

@[simp] lemma map (i : S →+* T) (e : i.comp a = b) :
    (sm V).map i e (y.over a) = y.over b :=
  GS.map_map_eq _ e _

def tabs : Tabs := sight (y.pt ℚ) (z.pt ℚ)

def OnChart (a : ℤ →+* S) : Prop := On (y.over a) (z.over a) (y.tabs z)

lemma chart_self (a : ℤ →+* S) : y.OnChart y a := by
  rw [OnChart,tabs,sight_of_aff (y.aff _) (y.aff _), sub_self, spot_zero]
  exact .diag (y.aff a)

lemma chart : y.OnChart z (algebraMap ℤ ℚ) :=
  on_sight ..

lemma chart_of_disjoint (h : z.pt ℚ ≠ y.pt ℚ) (d : Aff (z.over a - y.over a)) :
    y.OnChart z a := by
  rw [OnChart,tabs,sight_of_aff (y.aff _) (z.aff _), spot_off (sub_ne_zero.mpr h)]
  exact .of_aff (y.aff _) (z.aff _) d

variable [Algebra ℚ K]

lemma disjoint (h : z.pt ℚ ≠ y.pt ℚ) (k : ℤ →+* K) :
    Aff (z.over k - y.over k) := by
  have r := (aff_iff.mpr (sub_ne_zero.mpr h)).map (algebraMap ℚ K)
    (Subsingleton.elim _ k)
  rwa [map_sub, map, map] at r

end Mark

abbrev via (K : Type) [Field K] [Algebra ℚ K] := (algebraMap ℚ K).comp (algebraMap ℤ ℚ)

namespace Book

variable (B : Book V E P)

def front (y z : Mark V) (a : ℤ →+* S) : (B.Q.obj a).E :=
  B.Q.page (y.over a) (z.over a) (y.tabs z)

lemma map_front {y z : Mark V} {a : ℤ →+* S} {b : ℤ →+* T}
    (h : y.OnChart z a) (i : S →+* T) (e : i.comp a = b) :
    B.Q.map i e (B.front y z a) = B.front y z b := by
  rw [front, B.Q.map_page h, Mark.map, Mark.map]
  rfl

def pt (y : Mark V) : E.pts ℚ :=
  B.iso.hom.onPts ℚ (y.pt ℚ)

/-- Distinguished rational frame for the cyclic formula. -/
def h (y z : Mark V) : (P.obj (algebraMap ℚ ℚ)).E :=
  B.M.app _ (B.front y z (algebraMap ℤ ℚ))

lemma fst (y z : Mark V) : (P.obj _).fst (B.h y z) = B.pt y :=
  (B.M.fst_app ..).trans (congrArg (B.iso.hom.onPts ℚ) (B.Q.fst (y.chart z)))

lemma snd (y z : Mark V) : (P.obj _).snd (B.h y z) = B.pt z :=
  (B.M.snd_app ..).trans (congrArg (B.iso.hom.onPts ℚ) (B.Q.snd (y.chart z)))

variable [Algebra ℚ K]

abbrev decode (K : Type) [Field K] [Algebra ℚ K] : E.pts K ≃+ (sm V).pt (via K) :=
  (GS.isoPt B.iso (algebraMap ℚ K)).symm

lemma via_point (K : Type) [Field K] [Algebra ℚ K] (y : Mark V) :
    B.iso.hom.onPts K (y.over (via K)) = E.extend ℚ K (B.pt y) := by
  rw [← y.map (algebraMap ℚ K) rfl]
  exact B.iso.hom.naturality (f := algebraMap ℚ ℚ) _ rfl _

lemma via_frame (K : Type) [Field K] [Algebra ℚ K] (y z : Mark V) :
    B.M.app (algebraMap ℚ K) (B.front y z (via K)) =
      P.map (algebraMap ℚ K) rfl (B.h y z) := by
  rw [← B.map_front (y.chart z) (algebraMap ℚ K) rfl]
  exact B.M.naturality (f := algebraMap ℚ ℚ) _ rfl _

structure Reading (k : ℤ →+* K) where
  i : (sm V).bc k ≅ E.toGS.bc (algebraMap ℚ K)
  r : (B.Q.bc k).Morphism (P.bc (algebraMap ℚ K)) i.hom i.hom
  point (y : Mark V) :
    i.hom.onPts K (y.over k) = E.extend ℚ K (B.pt y)
  frame (y z : Mark V) :
    r.app (algebraMap K K) (B.front y z k) =
      P.map (algebraMap ℚ K) rfl (B.h y z)

lemma read (k : ℤ →+* K) : Nonempty (B.Reading k) := by
  rw [Subsingleton.elim k (via K)]
  exact ⟨⟨(GS.baseChange (algebraMap ℚ K)).mapIso B.iso,
    B.M.bc (algebraMap ℚ K), B.via_point K, B.via_frame K⟩⟩

lemma decode_pt (K : Type) [Field K] [Algebra ℚ K] (y : Mark V) :
    B.decode K (E.extend ℚ K (B.pt y)) = y.over (via K) := by
  rw [← B.via_point]
  exact (B.decode K).apply_symm_apply _

def frame (x : E.pts K) (z : Mark V) : (P.obj (algebraMap ℚ K)).E :=
  B.M.app (algebraMap ℚ K) (B.Q.lead (B.decode K x) (z.over (via K)))

lemma frame_fst (x : E.pts K) (z : Mark V) : (P.obj _).fst (B.frame x z) = x :=
  (B.M.fst_app ..).trans
    ((congrArg (B.iso.hom.onPts K) (B.Q.fst (on_sight ..))).trans
      ((B.decode K).symm_apply_apply x))

lemma frame_snd (x : E.pts K) (z : Mark V) :
    (P.obj _).snd (B.frame x z) = E.extend ℚ K (B.pt z) :=
  (B.M.snd_app ..).trans
    ((congrArg (B.iso.hom.onPts K) (B.Q.snd (on_sight ..))).trans (B.via_point K z))

variable {L : Type} [Field L] [Algebra ℚ L]

lemma decode_map (i : K →ₐ[ℚ] L) (x : E.pts K) :
    B.decode L (E.mapPts i x) = (sm V).map i.toRingHom (Subsingleton.elim ..) (B.decode K x) :=
  B.iso.inv.naturality i.toRingHom i.comp_algebraMap x

lemma map_frame (i : K →ₐ[ℚ] L) (x : E.pts K) (z : Mark V) :
    P.map i.toRingHom i.comp_algebraMap (B.frame x z) = B.frame (E.mapPts i x) z := by
  rw [frame, frame, decode_map, ← z.map i.toRingHom (Subsingleton.elim ..)
    (a := via K) (b := via L), ← B.Q.map_lead]
  exact (B.M.naturality _ i.comp_algebraMap _).symm

lemma lead_mark (K : Type) [Field K] [Algebra ℚ K] (y z : Mark V) :
    B.Q.lead (y.over (via K)) (z.over (via K)) = B.front y z (via K) := by
  rw [Scroll.lead, front, ← y.map (algebraMap ℚ K) rfl, ← z.map (algebraMap ℚ K) rfl, sight_map]
  rfl

variable {ι : Type} [Fintype ι]

def entry (x : ι → E.pts K) (y z : Mark V) : Kˣ :=
  B.Q.entry (fun l => B.decode K (x l)) (y.over (via K)) (z.over (via K))

variable {x : ι → E.pts K} {y : Mark V}

lemma decode_sum (e : ∑ l, x l = E.extend ℚ K (B.pt y)) :
    ∑ l, B.decode K (x l) = y.over (via K) := by
  rw [← map_sum, e, B.decode_pt]

lemma entry_sum (e : ∑ l, x l = E.extend ℚ K (B.pt y)) (z : Mark V) :
    (P.obj (algebraMap ℚ K)).h.sum (E.extend ℚ K (B.pt z)) (fun l => B.frame (x l) z) =
      B.entry x y z • P.map (algebraMap ℚ K) rfl (B.h y z) := by
  have s := B.Q.lead_sum (B.decode_sum e) (z.over (via K))
  rw [B.lead_mark] at s
  rw [← B.via_point, ← B.via_frame, ← B.M.app_smul, entry, ← s]
  exact (B.M.app_h_sum _ (fun _ => B.Q.snd (on_sight ..))).symm

theorem entry_ratio (e : ∑ l, x l = E.extend ℚ K (B.pt y)) (z : Mark V) :
    Ratio (W := V.map (via K)) (fun l => B.decode K (x l))
      (y.over (via K)) (z.over (via K)) (B.entry x y z) :=
  (B.Q.base (via K)).entry_ratio (B.decode_sum e) (y.aff (via K)) _

lemma map_entry (e : ∑ l, x l = E.extend ℚ K (B.pt y)) (z : Mark V) (i : K →ₐ[ℚ] L) :
    i (B.entry x y z) =
      (B.entry (fun l => E.mapPts i (x l)) y z : L) := by
  have m := B.Q.map_entry (B.decode_sum e) (z.over (via K)) i.toRingHom
    (Subsingleton.elim _ (via L))
  rw [Mark.map, Mark.map] at m
  unfold entry
  simp_rw [decode_map]
  exact m

end Book
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
