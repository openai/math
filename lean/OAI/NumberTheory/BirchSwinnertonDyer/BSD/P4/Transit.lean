module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Aligned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Radial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Propagation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Law
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI

/-!
# Reading a score via comparison of rational cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Parity.Aligned

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol Paired
variable {P : Probe.{0}} {p : Nat.Primes}

private lemma separated_bound {X : P.RAb} (tf : Adic.TF p X)
    {U : P.RAb} (i : U ⟶ X) [Mono i] {B : Subobject X} (pc : PCompact p (B : P.RAb))
    {k : ℕ} (h : Adic.scale p k (imageSubobject i) ≤ B) : Adic.Separated p U := by
  rw [Adic.scale_nat, imageSubobject_mono] at h
  change Subobject.MapsTo (p.val ^ k • 𝟙 X) _ _ at h
  have := (tf.pow k).mono
  have := mono_of_mono_fac h.restrict_arrow
  exact pc.separated.of_mono ((Subobject.underlyingIso i).inv ≫ h.restrict)

variable {R : ℤ → P.RAb} {s : Paired.Sums R} {B : ∀ n, Subobject (R n)}
variable [P.Saturated] {d : Diff s} {t : Graph.Inland P p}
  (a : Aligned p s d B t)
include a

lemma separated
    {J : Jars s} {W : P.RAb} {w : W ⟶ (s 0).pt}
    {V : CochainComplex P.RAb ℤ} {k : Into s V}
    (h : Dials p s d B J w V k) (n : ℤ) (tf : Adic.TF p (s n).pt) :
    Adic.Separated p (V.X n) := by
  have pc (j) : PCompact p (B j) :=
    ((t.x.R j).pc_unit p).iso (calibrated_iso p _ a.u a.unit j).choose
  obtain ⟨b, _, hi⟩ := h.close.1.big.choose_poly
  have := h.mono n
  apply separated_bound tf (k n)
    (((pc (n-1)).biprod (pc n)).iso ((BinSum.std _ _).iso ((s n).subSum _ _))) (k := b n)
  rw [h.range]
  apply (hi n).trans
  by_cases hn : n = 0
  · subst n; rw [hollow, Function.update_self]; exact bot_le
  rw [hollow, Function.update_of_ne hn]

end BSD.P4.Parity.Aligned

namespace BSD.P4.Graph.Quorum.Call.Load

open Probe SharedCat Local Landing Basin Strict Reflex
open Tilt Parity Log P3.Raw Rec P3.Vol P3.Paired Nest
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
set_option maxHeartbeats 65000

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} (k : h.Load) (p : Nat.Primes)

local notation "◯" => (some p.val)
local notation:max "♭₀" => Frac.functor ◯
local notation:max "♭" => CategoryTheory.Functor.map ♭₀
local notation:max "𝒬" => Frac.obj ◯
local notation:max "η" => Frac.ι ◯
local notation "T" => Torch B.toContext p
local notation "U" => B.R.W.evalA.obj (wick B)

section wick
variable (B)

/-- Calibrate the arithmetic unit against the integral unit. -/
def wickWire : T ⟶ (U).adic p :=
  B.win p ≫ (head B.R p (wick B)).inv

lemma wickWire_hull : Frac.Hull ◯ (wickWire B p) :=
  (B.win_tie p).hull.post (head B.R p (wick B)).symm

private lemma tie : (keel B.R p).Tie (X := B.filament) ((U).unitι p ≫ (head B.R p (wick B)).hom) :=
  let h := (flotilla B.R p).calibration.tie (U) ((bud B.R).obj (wick B)).good
  ⟨h.mono, h.wt_eq⟩

private lemma knitWire : ∃ e : T ≅ (U).unit p, wickWire B p = e.hom ≫ (U).unitι p := by
  refine ⟨(B.win_tie p).iso ≪≫ (tie B p).iso.symm, ?_⟩
  erw [← cancel_mono (head B.R p (wick B)).hom, wickWire, assoc, Iso.inv_hom_id, comp_id]
  rw [assoc, Iso.trans_hom, Iso.symm_hom, assoc]
  refine Eq.trans (B.win_tie p).iso_arrow.symm (congrArg ((B.win_tie p).iso.hom ≫ ·) ?_)
  exact ((tie B p).iso.eq_inv_comp).mpr (tie B p).iso_arrow

lemma completeWire : Adic.Complete p T :=
  ((U).pc_unit p).complete.transport (knitWire B p).choose.symm

def wireAction : ℤ_[p] →+* End T := Adic.smul p (completeWire B p)

private lemma scalarWire (a : ℤ_[p]) :
    wireAction B p a ≫ wickWire B p =
      wickWire B p ≫ (U).padicScalars p a := by
  obtain ⟨e, he⟩ := knitWire B p
  rw [he, assoc, Lat.unit_act, wireAction, Adic.smul_apply]
  exact Adic.act_nat_assoc ..

end wick

section pack

variable (Q)

def comb : block ι T ⟶ (source B ι).adic p :=
  biproduct.desc (Q.z p) ≫ ((Q.pitch p) ≪≫ head B.R p (B.pool.J Y)).inv

lemma comb_span : IsIso (♭ (comb Q p)) := by
  rw [comb, Functor.map_comp]
  have := (Q.isSpun p).span
  infer_instance

private lemma comb_col (i : ι) :
    inBlock T i ≫ comb Q p = wickWire B p ≫ ((eggs B ι).col i).adic p := by
  erw [comb, ← cancel_mono ((Q.pitch p) ≪≫ head B.R p (B.pool.J Y)).hom,
    assoc, assoc, Iso.inv_hom_id, comp_id, inBlock, biproduct.ι_desc,
    assoc]
  refine Eq.trans ?_ (congrArg (wickWire B p ≫ ·) (Q.pitch_col p i)).symm
  erw [wickWire, assoc, Iso.inv_hom_id_assoc]

end pack

lemma proclaims : (k.whistle p).Heard ↔ GoodMarks (k.score p) (k.verse.note.adic p) := by
  erw [k.hear (tune B ι) (.finite p) (Q.pitch p)]
  exact iff_of_eq (congrArg (GoodMarks (k.score p))
    (Lat.realizeMap_toQ (.finite p) k.verse.note))

private lemma zi {C : Type*} [Category* C] [HasZeroMorphisms C] {X Y : C} (e : X ≅ Y) :
    IsZero X ↔ IsZero Y :=
  ⟨(·.of_iso e.symm), (·.of_iso e)⟩

lemma localScore (i : ℤ) : Frac.IsLocal ◯ ((k.score p).X i) :=
  Frac.isLocal_obj ◯ ((k.verse.s i).pt.unit p)

private lemma unity (i : ℤ) :
    (k.score p).ExactAt i ↔ IsZero (k.K.homology i).arch := by
  rw [exactAt_iff_isZero_homology]
  exact (zi (k.K.mapHomologyIso (QForm.realizeFunctor _ (.finite p)) i)).trans
    (QForm.isZero_realize_iff (.finite p) _)

lemma luck_iff : k.Luck ↔ (k.score p).ExactAt 2 :=
  ⟨(· p), fun g q => (k.unity q _).mpr ((k.unity p _).mp g)⟩

private lemma score_cycle : k.verse.note.adic p ≫ (k.score p).d 1 2 = 0 := by
  erw [score_d]
  let F := Lat.adicFunctor B.R.sat p
  exact ((F.map_comp ..).symm.trans (congrArg F.map k.verse.cycle)).trans (F.map_zero ..)

private abbrev anthem :=
  clsHom (k.score p) 1 (k.verse.note.adic p) (k.score_cycle p)

variable (E : CochainComplex B.R.sat.RAb ℤ)

/-- Transit of marked rational cohomology for an integral exit complex.
Positive-degree isomorphisms; also low exactness and torsion-freeness.
We compare classes via representatives. -/
structure Transit where
  f : E ⟶ k.score p
  low (i : ℤ) : i ≤ 0 → IsZero (E.homology i)
  tf : Adic.TF p (E.homology 1)
  spans (i : ℤ) : 0 < i → Frac.Hull ◯ (homologyMap f i)
  α (m : Marking Y) : 𝒬 T ⟶ 𝒬 (E.homology 1)
  linked (m : Marking Y) :
    IsRep (k.score p) ♭₀ 1 (♭ (wickWire B p ≫ (k.note m).adic p))
      (α m ≫ ♭ (homologyMap f 1))

variable {p k E}

namespace Transit

variable (t : k.Transit p E)
include t

private lemma higher (i : ℤ) (hi : 0 < i) :
    (k.score p).ExactAt i ↔ IsZero (𝒬 (E.homology i)) := by
  rw [exactAt_iff_isZero_homology]
  exact (zi (t.spans i hi).iso).symm

lemma luck : k.Luck ↔ IsZero (𝒬 (E.homology 2)) :=
  (k.luck_iff p).trans (t.higher 2 (by decide))

private lemma scan {x : (U).adic p ⟶ (k.score p).X 1}
    {y : 𝒬 T ⟶ 𝒬 (E.homology 1)}
    (h : IsRep (k.score p) ♭₀ 1 (♭ (wickWire B p) ≫ ♭ x) (y ≫ ♭ (homologyMap t.f 1))) :
    x = 0 ↔ y = 0 := by
  have := (t.spans 1 (by decide)).isIso
  have := (wickWire_hull B p).isIso
  have := (k.score p).isIso_pOpcycles 0 1 (by simp) (k.score_zero p)
  have := (k.localScore p 1).isIso_ι
  rw [← cancel_mono (♭ (homologyMap t.f 1)), zero_comp,
    ← cancel_mono (♭ ((k.score p).homologyι 1)), ← h.eq,
    zero_comp, ← zero_comp (f := ♭ ((k.score p).pOpcycles 1)),
    cancel_mono, ← comp_zero (f := ♭ (wickWire B p)), cancel_epi]
  constructor
  · intro e; rw [e, Functor.map_zero]
  · intro e; rw [← cancel_mono (η ((k.score p).X 1)), ← Frac.ι_map, e, comp_zero, zero_comp]

lemma rel {κ : Type} [Fintype κ] (ms : κ → Marking Y) (a : κ → ℤ_[p]) :
    k.NoteRel p ms (fun i => a i) ↔ (∑ i, ♭ (wireAction B p (a i)) ≫ t.α (ms i)) = 0 := by
  apply t.scan
  erw [Functor.map_sum, comp_sum, sum_comp]
  refine IsRep.sum _ (fun i _ => ?_)
  erw [← Functor.map_comp, ← assoc, ← scalarWire, assoc, Functor.map_comp]
  erw [assoc (♭ (wireAction B p (a i))) (t.α (ms i))]
  exact (t.linked (ms i)).comp _

omit t in
private lemma comb_rep (i : ι) :
    IsRep (k.score p) ♭₀ 1
      (♭ (wickWire B p ≫ (k.note (Q.ms i)).adic p))
      (♭ (inBlock T i) ≫ ♭ (comb Q p) ≫ ♭ (k.anthem p)) := by
  rw [← assoc, ← Functor.map_comp, comb_col, ← k.note_ms]
  let L := Lat.adicFunctor B.R.sat p
  have e : (((eggs B ι).col i ≫ k.verse.note)).adic p =
      ((eggs B ι).col i).adic p ≫ k.verse.note.adic p := L.map_comp ..
  erw [e, ← assoc, Functor.map_comp]
  exact (isRep_clsHom _ _ _ _ _).comp _

private lemma anthem_eq (b : 𝒬 (block ι T) ⟶ 𝒬 (E.homology 1))
    (hb : ∀ i, ♭ (inBlock T i) ≫ b = t.α (Q.ms i)) :
    b ≫ ♭ (homologyMap t.f 1) = ♭ (comb Q p) ≫ ♭ (k.anthem p) := by
  apply Frac.hom_ext (Frac.isLocal_obj _ _)
  apply biproduct.hom_ext'
  intro i
  change inBlock T i ≫ _ = inBlock T i ≫ _
  rw [← assoc, ← assoc (inBlock T i), ← Frac.ι_map, assoc, assoc, ← assoc _ b, hb,
    (t.linked (Q.ms i)).unique (comb_rep i)]

lemma hears (b : 𝒬 (block ι T) ⟶ 𝒬 (E.homology 1))
    (hb : ∀ i, ♭ (inBlock T i) ≫ b = t.α (Q.ms i)) :
    (k.whistle p).Heard ↔ Solo p E b := by
  rw [k.proclaims, goodMarks_iff _ _ (k.score_cycle p) (k.score_zero p)]
  apply and_congr
  · have hs : Frac.IsLocal ◯ ((source B ι).adic p) := Frac.isLocal_obj _ _
    have a := t.spans 1 (by decide)
    have := a.isIso
    have := a.loc.isIso_ι
    have := hs.isIso_ι
    have := comb_span Q p
    rw [← isIso_comp_right_iff b (♭ (homologyMap t.f 1)), t.anthem_eq b hb,
      isIso_comp_left_iff,
      ← isIso_comp_left_iff (η _) (♭ (k.anthem p)), Frac.ι_map, isIso_comp_right_iff]
    rfl
  · constructor
    · intro h i hi
      by_cases i0 : i ≤ 0
      · exact ♭₀.map_isZero (t.low i i0)
      exact (t.higher i (by omega)).mp (h i (by omega))
    · intro h i hi
      exact (t.higher i (by omega)).mpr (h i hi.ne')

end Transit

/-! ## Building a transit from a positive lattice -/

private lemma localScore_homology (i : ℤ) : Frac.IsLocal ◯ ((k.score p).homology i) :=
  (Frac.isLocal_obj ◯ (QForm.completion p (k.K.homology i))).of_iso
    (k.K.mapHomologyIso (QForm.realizeFunctor _ (.finite p)) i).symm

private lemma slotwise {C : Type*} [Category* C] [Abelian C]
    {K W : CochainComplex C ℤ} (f : K ⟶ W)
    (hK : K.d 0 1 = 0) (hW : W.d 0 1 = 0)
    (hf : ∀ i, 0 < i → IsIso (f.f i))
    (i : ℤ) (hi : 0 < i) :
    IsIso (homologyMap f i) := by
  have h3 : Mono (f.f ((ComplexShape.up ℤ).next i)) := by
    have := hf ((ComplexShape.up ℤ).next i) (by simp; omega)
    infer_instance
  by_cases h : i = 1
  · subst i
    have := K.isIso_homologyπ _ _ (by simp) hK
    have := W.isIso_homologyπ _ _ (by simp) hW
    rw [← isIso_comp_left_iff (K.homologyπ 1), homologyπ_naturality, isIso_comp_right_iff]
    exact ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
      ((shortComplexFunctor _ _ _).map f) (hf 1 hi) h3
  · have := hf ((ComplexShape.up ℤ).prev i) (by simp; omega)
    exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
      ((shortComplexFunctor _ _ _).map f)
      (inferInstanceAs (Epi (f.f ((ComplexShape.up ℤ).prev i)))) (hf i hi) h3

/-- Construct the transit via a positive lattice in the reduced realization,
entered through an integral quasi-isomorphism. -/
def transit {V : CochainComplex B.R.sat.RAb ℤ} (u : E ⟶ V) [QuasiIso u] (v : V ⟶ k.score p)
    (pos : ∀ i ≤ (0 : ℤ), IsZero (V.X i))
    (mono : Mono (v.f 1))
    (span : ∀ i, 0 < i → IsIso (♭ (v.f i)))
    (a : Marking Y → (𝒬 T ⟶ 𝒬 (E.homology 1)))
    (rides : ∀ m, ∃ x, IsRep V ♭₀ 1 x (a m ≫ ♭ (homologyMap u 1)) ∧
      x ≫ ♭ (v.f 1) = ♭ (wickWire B p ≫ (k.note m).adic p)) :
    k.Transit p E where
  f := u ≫ v
  α := a
  linked m := by
    obtain ⟨x, hx, e⟩ := rides m
    erw [← e, homologyMap_comp, Functor.map_comp, ← assoc]
    exact hx.map _
  low i hi :=
    ((V.exactAt_iff_isZero_homology _).mp (.of_isZero (pos i hi))).of_iso
      (asIso (homologyMap u i))
  tf := by
    have iso : IsIso (p.val • 𝟙 ((k.score p).X 1)) := k.localScore p 1 0
    have tf : Adic.TF p ((k.score p).X 1) := by unfold Adic.TF; infer_instance
    have := V.isIso_homologyπ 0 1 (by simp) ((pos _ le_rfl).eq_of_src ..)
    exact (tf.of_mono (v.f 1)).of_mono
      (homologyMap u 1 ≫ inv (V.homologyπ 1) ≫ V.iCycles 1)
  spans i hi := by
    refine ⟨localScore_homology i, ?_⟩
    rw [homologyMap_comp, Functor.map_comp, isIso_comp_left_iff,
      ← isIso_comp_left_iff (V.mapHomologyIso ♭₀ i).hom,
      ← mapHomologyIso_hom_naturality, isIso_comp_right_iff]
    refine slotwise _ ?_ ?_ span i hi
    · exact ((♭₀.map_isZero (pos _ le_rfl))).eq_of_src ..
    · exact (congrArg ♭ (k.score_zero p)).trans (♭₀.map_zero ..)

/-! ## Putting the transit and the parity-fold calculation side by side -/

variable {R : ℤ → B.R.sat.RAb}
  {S' : P3.Paired.Sums R} {d : Parity.Diff S'}
  {L : ∀ n, Subobject (R n)} {J : Jars S'}
  {V : CochainComplex B.R.sat.RAb ℤ} {i : Into S' V}
  {w : block ι (Torch B.toContext p) ⟶ (S' 0).pt}
  (g : Dials p S' d L J w V i)

section
variable (k p)
local notation "F" => Lat.adicFunctor B.R.sat p

abbrev loud : ∀ n : ℤ, (k.score p).X n ⟶ (k.score p).X (n+1) :=
  (k.whistle p).loud.d (k.verse.slot F)

lemma loud_pos (n : ℤ) (hn : 0 < n) :
    k.loud p n = (k.score p).d n (n+1) :=
  (k.verse.sent_ne F (Q.pitch p) n hn.ne').trans (k.score_d p n).symm

local notation "seat" => CategoryTheory.Functor.mapIso F k.verse.seat
local notation "J" => head B.R p (B.pool.J Y)

private lemma loud_zero :
    (Q.pitch p).hom ≫ Iso.hom seat ≫ k.loud p 0 = k.verse.note.adic p := by
  erw [loud, k.verse.sent_zero F (Q.pitch p)]
  exact (congrArg ((Q.pitch p).hom ≫ ·) ((seat).hom_inv_id_assoc _)).trans
    ((Q.pitch p).hom_inv_id_assoc _)

private lemma wires (j : ι) :
    inBlock T j ≫ comb Q p ≫ k.verse.note.adic p =
      wickWire B p ≫ (k.note (Q.ms j)).adic p := by
  erw [← assoc, comb_col, assoc, ← k.note_ms]
  exact congrArg (wickWire B p ≫ ·) ((F).map_comp ..).symm

private lemma chord :
    comb Q p ≫ (Q.pitch p).hom ≫ Iso.hom J = biproduct.desc (Q.z p) :=
  let a := ((Q.pitch p) ≪≫ J)
  (assoc (biproduct.desc (Q.z p)) a.inv a.hom).trans (by erw [Iso.inv_hom_id, comp_id])

local notation "R" => B.vista Y p

private lemma insert_chain {C : Type*} [Category* C] {b z u j t x N : C}
    {r : b ⟶ u} {h : u ⟶ j} {l : j ⟶ z} {p : b ⟶ z}
    {f : z ⟶ t} {p' : b ⟶ t}
    {a : t ⟶ N} {e : x ⟶ N} {s : j ⟶ x}
    (z : r ≫ h ≫ l = p)
    (za : p' = p ≫ f)
    (zf : l ≫ f ≫ a = s ≫ e) :
    p' ≫ a = (r ≫ h ≫ s) ≫ e := by
  subst p p'
  simp only [assoc, zf]

/-- Degree-zero frame. -/
def neck : block ι T ⟶ (k.score p).X 0 :=
  comb Q p ≫ (Q.pitch p).hom ≫ Iso.hom seat

lemma insert_at_zero (e : (k.score p).X 0 ≅ (S' 0).pt)
    (a : ((R).slot r₀.ell).term 0 ⟶ (S' 0).pt)
    (hz : Iso.hom J ≫ ((R).foot r₀.ell).hom ≫ a = Iso.hom seat ≫ e.hom) :
    biproduct.desc (Q.w p) ≫ a = k.neck p ≫ e.hom := by
  have h : biproduct.desc (Q.w p) = biproduct.desc (Q.z p) ≫ ((R).foot r₀.ell).hom :=
    (desc_post ..).symm
  exact insert_chain (chord p) h hz

private lemma neck_col (j : ι) :
    inBlock T j ≫ k.neck p ≫ k.loud p 0 =
      wickWire B p ≫ (k.note (Q.ms j)).adic p := by
  rw [neck, assoc, assoc]
  erw [k.loud_zero p]
  exact wires k p j
end

local notation "G" => Lat.adicFunctor B.R.sat p
local notation:max "place" => CategoryTheory.Functor.map G

/-- The two comparisons on the same positive-degree complex V.
Positive transit, and folded comparison by the same projections
after removal of degree zero (`pins`, `tip`).
The peg rate equals c. -/
structure Junction (k : h.Load) (α : Marking Y → (𝒬 T ⟶ 𝒬 (E.homology 1)))
    (c : ℝ) where
  t : k.Transit p E
  marks : t.α = α
  b : 𝒬 (block ι T) ⟶ 𝒬 (E.homology 1)
  col (i : ι) : ♭ (inBlock T i) ≫ b = t.α (Q.ms i)
  V : CochainComplex B.R.sat.RAb ℤ
  u : E ⟶ V
  quasi : QuasiIso u
  v : V ⟶ k.score p
  read : u ≫ v = t.f
  positive : ∀ n ≤ (0 : ℤ), IsZero (V.X n)
  span : ∀ n, 0 < n → IsIso (♭ (v.f n))
  β : 𝒬 (block ι T) ⟶ 𝒬 (V.homology 1)
  at_mark : b ≫ ♭ (homologyMap u 1) = β
  tf : ∀ i, Adic.TF p (V.X i)
  pc : ∀ i, PCompact p (V.X i)
  peg : Peg V β (k.whistle p).reply
  pins (j n hn) :
    peg.tooth j ≫ (Aligned.door k.verse (Q.pitch p) j).hom ≫
      place (k.verse.π n j hn) ≫ η _ = ♭ (tot.π _ n hn ≫ v.f n)
  tip : peg.tip ≫ ♭ (comb Q p ≫ (Q.pitch p).hom) =
    (Aligned.door k.verse (Q.pitch p) 0).hom ≫ place k.verse.rest ≫ η _
  charge : peg.rate = c

abbrev Paid (k : h.Load) (α : Marking Y → (𝒬 T ⟶ 𝒬 (E.homology 1)))
    (c : ℝ) : Prop := Nonempty (k.Junction α c)

section
variable {α : Marking Y →
      (Frac.obj (some p.val) (Torch B.toContext p) ⟶ Frac.obj (some p.val) (E.homology 1))}
  {c : ℝ}
  (a : k.Junction α c)
include a

/-- Peg orientation followed by transport from alternating
parity-cohomology volume for V back to that for the input. -/
def Junction.orient (x : ℝ) : ℝ :=
  a.peg.orient x +
    logDet (♭ (tot.map (homologyMap a.u ·) 0)) -
    logDet (♭ (tot.map (homologyMap a.u ·) 1))

lemma Junction.orientation (sums : Parity.Sums p (E.homology ·)) :
    a.orient (a.peg.rate - generator p (block ι T)) = alternating p (E.homology ·) := by
  have := a.quasi
  have price i : index (♭ (tot.map (homologyMap a.u ·) i)) = 0 := by
    have := tot.isIso_map (homologyMap a.u ·) i (fun _ ↦ inferInstance)
    exact (sums i).index_iso _
  have counted := sums.iso (fun n ↦ asIso (homologyMap a.u n))
  rw [Junction.orient, a.peg.orientation counted, alternating, alternating]
  dsimp only [index] at price
  linear_combination price 1 - price 0

lemma Junction.charged (hb : Based (E.homology ·) a.b) :
    nu (E.homology ·) a.b - (k.whistle p).shift = c := by
  have := a.quasi
  let h n := asIso (homologyMap a.u n)
  obtain ⟨_, e⟩ := a.peg.priced (hb.of_iso h a.at_mark)
  erw [nu_iso (Q.isSpun p).adm hb h a.at_mark, ← e]
  exact a.charge

end

private lemma square {C : Type*} [Category* C] {X W L K Y S R : C}
    {i : X ⟶ W} {f : W ⟶ L} {d : L ⟶ K} {x : X ⟶ Y} {y : Y ⟶ K}
    {e₀ : L ⟶ S} {e₁ : K ⟶ R} {d' : S ⟶ R} {w : W ⟶ S}
    (h : i ≫ f ≫ d = x ≫ y) (m : e₀ ≫ d' = d ≫ e₁) (u : w = f ≫ e₀) :
    i ≫ w ≫ d' = x ≫ y ≫ e₁ := by
  rw [u, assoc, m, ← assoc x, ← h, assoc, assoc]

include g

private lemma pos (n : ℤ) (hn : n ≤ 0) : IsZero (V.X n) := by
  have := g.mono n
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (i n), zero_comp, id_comp]
  obtain h|rfl := hn.lt_or_eq
  · exact (g.nonneg _ h).eq_of_tgt ..
  rw [← imageSubobject_arrow_comp (i 0)]
  have : (imageSubobject (i 0)).arrow = 0 := by rw [g.range, g.blank]; simp
  rw [this, comp_zero]

section

variable (u : E ⟶ V) [QuasiIso u]
    (e : ∀ n, (k.score p).X n ≅ (S' n).pt)

lemma paid
    (comm : ∀ n, (e n).hom ≫ d n = k.loud p n ≫ (e (n+1)).hom)
    (wire : w = k.neck p ≫ (e 0).hom)
    (α : Marking Y → (𝒬 T ⟶ 𝒬 (E.homology 1)))
    (rides : ∀ m, ∃ y, IsRep V ♭₀ 1 y (α m ≫ ♭ (homologyMap u 1)) ∧
      y ≫ ♭ (i 1) = ♭ (wickWire B p ≫ (k.note m).adic p ≫ (e 1).hom))
    (a : Aligned p S' d L (k.whistle p))
    (exact_e : e = a.ruler)
    (c : ℝ) (low : altSum p (pad _ J w) (Parity.split S' L) = c) :
    k.Paid α c := by
  let v : V ⟶ k.score p := CochainComplex.ofHom (fun n => i n ≫ (e n).inv) (by
    intro n
    rcases le_or_gt n 0 with hn|hn
    · exact (pos g n hn).eq_of_src ..
    rw [assoc, ← cancel_mono (e (n+1)).hom, assoc, assoc, ← k.loud_pos p n hn, ← comm,
      Iso.inv_hom_id_assoc, assoc, assoc, Iso.inv_hom_id, comp_id, g.comm])
  have mono : Mono (v.f 1) := by
    have := g.mono 1
    exact inferInstanceAs (Mono (i 1 ≫ (e 1).inv))
  have span n (hn : 0 < n) : IsIso (♭ (v.f n)) := by
    change IsIso (♭ (i n ≫ (e n).inv))
    rw [Functor.map_comp]
    have := g.span n hn.ne'
    infer_instance
  let t := transit u v (pos g) mono span α (by
    intro m
    obtain ⟨y, hy, ey⟩ := rides m
    refine ⟨y, hy, ?_⟩
    change y ≫ ♭ (i 1 ≫ (e 1).inv) = _
    rw [Functor.map_comp, ← assoc, ey, ← Functor.map_comp]
    erw [assoc (wickWire B p), assoc _ (e 1).hom, Iso.hom_inv_id, comp_id])
  obtain ⟨β, hk⟩ := g.exists_focus
  let h := asIso (homologyMap u 1)
  let b := β ≫ ♭ h.inv
  have hb : b ≫ ♭ (homologyMap u 1) = β := by
    erw [assoc, ← Functor.map_comp, h.inv_hom_id, ♭₀.map_id, comp_id]
  have col j : ♭ (inBlock T j) ≫ b = α (Q.ms j) := by
    rw [← cancel_mono (♭ (homologyMap u 1)), assoc, hb]
    obtain ⟨y, hy, ey⟩ := rides (Q.ms j)
    refine (hk.rep g ?_).unique hy
    rw [← Functor.map_comp, ey]
    exact congrArg ♭ (square (k.neck_col p j) (comm 0) wire).symm
  obtain ⟨peg, pay, pins, tip⟩ := a.graticule g hk
  erw [← exact_e] at pins tip
  have ambient n : Adic.TF p (S' n).pt := by
    have : IsIso (p.val • 𝟙 (S' n).pt) := (k.localScore p n).of_iso (e n) 0
    unfold Adic.TF; infer_instance
  have tf n : Adic.TF p (V.X n) :=
    have := g.mono n
    (ambient n).of_mono (i n)
  have pc n := (peg.terms.member n).toTiny.pc (a.separated g n (ambient n))
  refine ⟨⟨t, rfl, b, col, V, u, inferInstance, v, rfl, pos g, span, β, hb, tf, pc, peg,
    pins, ?_, pay.trans low⟩⟩
  erw [wire, assoc, Iso.hom_inv_id_assoc] at tip
  have cancel : k.neck p ≫ place k.verse.seat.inv = comb Q p ≫ (Q.pitch p).hom := by
    erw [neck, assoc (comb Q p), assoc (Q.pitch p).hom, ← (G).mapIso_inv,
      Iso.hom_inv_id, comp_id]
  erw [cancel] at tip
  exact tip

end

end BSD.P4.Graph.Quorum.Call.Load

end OAI.NumberTheory.BirchSwinnertonDyer
