module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# q-arcs
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Modular.Beacon

open Filter Topology Common Sch GF Honda PowerSeries Auto UpperHalfPlane
open scoped LaurentSeries MatrixGroups

variable {G : GS ℚ}
abbrev Arc (G : GS ℚ) := G.pt (C.comp (algebraMap ℚ ℂ))

section

variable {A B : Type} [CommRing A] [CommRing B] {a : ℚ →+* A} {b : ℚ →+* B}

/-- Push along a ring homomorphism. -/
abbrev move (i : A →+* B) : G.pt a →+ G.pt b := G.map i (Subsingleton.elim ..)

lemma into (c : G.space.AffChart) {x : G.pt a} (hx : c.contains x)
    (i : A →+* B) : c.contains (move (b := b) i x) :=
  c.contains_map hx _ _

lemma into_iff (c : G.space.AffChart) [IsLocalRing A] [IsLocalRing B]
    (x : G.pt a) (i : A →+* B) [IsLocalHom i] :
    c.contains (move (b := b) i x) ↔ c.contains x :=
  c.contains_map_local_iff x i _

lemma footprint (c : G.space.AffChart) {x : G.pt a} (hx : c.contains x)
    (i : A →+* B) (r : c.S) :
    c.coord r (move (b := b) i x) = i (c.coord r x) :=
  c.coord_map hx _ _ _

lemma chart_data (c : G.space.AffChart) (i : c.S →+* A) :
    ∃ x : G.pt a, c.contains x ∧ ∀ r, c.coord r x = i r :=
  ⟨_,c.contains_map_pt i (Subsingleton.elim ..),fun r => (c.coord_map c.contains_pt ..).trans
    (congrArg i (c.coord_pt r))⟩

lemma descend (c : G.space.AffChart) {y : G.pt b} (hy : c.contains y)
    (i : A →+* B) (hi : Function.Injective i)
    (h : ∀ r, c.coord r y ∈ i.range) :
    ∃ x : G.pt a, c.contains x ∧ move i x = y := by
  simp only [c.coord_of_contains hy] at h
  choose f hf using h
  let u : c.S →+* A := {
    toFun := f
    map_zero' := hi (by simp [hf])
    map_one' := hi (by simp [hf])
    map_add' x y := hi (by simp [hf])
    map_mul' x y := hi (by simp [hf]) }
  obtain ⟨x,hx,k⟩ := chart_data (a := a) c u
  refine ⟨x,hx,c.eq_of_coord_eq (into c hx _) hy fun r => ?_⟩
  rw [footprint c hx,k,c.coord_of_contains hy]
  exact hf r

lemma coordinates (c : G.space.AffChart) {ι : Type} {w : ι → c.S} (hw : Generates c.a w)
    {x : G.pt a} (hx : c.contains x) (p : A → Prop)
    (base : ∀ q, p (a q)) (add : ∀ u v, p u → p v → p (u+v))
    (mul : ∀ u v, p u → p v → p (u*v))
    (gen : ∀ i, p (c.coord (w i) x)) (r : c.S) : p (c.coord r x) := by
  let := c.a.toAlgebra
  simp only [c.coord_of_contains hx] at gen ⊢
  have h : r ∈ Algebra.adjoin ℚ (Set.range w) := by rw [generates_iff.mp hw]; trivial
  induction h using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i,rfl⟩ := h; exact gen i
  | algebraMap q =>
      rw [← RingHom.comp_apply, Subsingleton.elim ((c.lift hx).comp (algebraMap ℚ _)) a]; exact base q
  | add _ _ _ _ h k => rw [map_add]; exact add _ _ h k
  | mul _ _ _ _ h k => rw [map_mul]; exact mul _ _ h k

lemma square {D E : Type} [CommRing D] [CommRing E] {d : ℚ →+* D} {e : ℚ →+* E}
    {i : A →+* B} {j : A →+* D} {k : B →+* E} {l : D →+* E}
    (he : ∀ x, k (i x) = l (j x)) (x : G.pt a) :
    move (b := e) k (move (b := b) i x) = move l (move (b := d) j x) :=
  (G.map_map_eq (RingHom.ext he) x).trans (G.map_map ..).symm

end

abbrev center : Arc G →+ G.pts ℂ := move constantCoeff
abbrev still : G.pts ℂ →+ Arc G := move C
abbrev flat : G.pts ℂ →+ G.pts F := move (algebraMap ℂ F)
abbrev germ : Arc G →+ G.pts ℂ⸨X⸩ := move (algebraMap _ _)
abbrev turn (g : GQ) : G.pts F →+ G.pts F := move (F.slash g).toRingEquiv.toRingHom

lemma center_still (x : G.pts ℂ) : center (still x) = x :=
  (G.map_map_eq (ij := RingHom.id _) (RingHom.ext fun a => constantCoeff_C a) x).trans (G.map_id x)

lemma at_center (c : G.space.AffChart) (t : Arc G) :
    c.contains (center t) ↔ c.contains t := by
  let : IsLocalHom (constantCoeff (R := ℂ)) := ⟨fun _ h => isUnit_iff_constantCoeff.mpr h⟩
  exact into_iff ..

variable (d : ℕ)

/-- Period field at width d. -/
def basin : IntermediateField ℂ F where
  carrier := {x | F.slash (GQ.upper d) x = x}
  algebraMap_mem' := AlgEquiv.commutes _
  add_mem' x y := (map_add ..).trans (congrArg₂ (· + ·) x y)
  mul_mem' x y := (map_mul ..).trans (congrArg₂ (· * ·) x y)
  inv_mem' _ h := (map_inv₀ ..).trans (congrArg Inv.inv h)

abbrev shore : G.pts (basin d) →+ G.pts F := move (basin d).val.toRingHom

lemma mem_basin (x : F) : x ∈ basin d ↔ x.mer.Period d := by
  rw [Mer.Period,← F.mer_slash]
  exact F.mer.injective.eq_iff.symm

variable [NeZero d]

lemma reach (x : basin d) : x.val.mer.HasQ d (x.val.qexp d) :=
  F.qexp_spec (NeZero.pos d) ((mem_basin ..).mp x.prop)

def view : basin d →ₐ[ℂ] ℂ⸨X⸩ where
  toFun x := x.val.qexp d
  map_zero' := F.qexp_eq (by simpa using Mer.q_zero (NeZero.pos d))
  map_one' := F.qexp_eq (by simpa using Mer.q_one (NeZero.pos d))
  map_add' x y := F.qexp_eq (by simpa using (reach d x).add (reach d y))
  map_mul' x y := F.qexp_eq (by simpa using (reach d x).mul (reach d y))
  commutes' z := F.qexp_eq (by simpa using Mer.q_const (NeZero.pos d) z)

abbrev overlook : G.pts (basin d) →+ G.pts ℂ⸨X⸩ := move (view d).toRingHom

/-- The arc t is a q-expansion of P at width d. -/
def Record (P : G.pts F) (t : Arc G) :=
  ∃ x, shore d x = P ∧ overlook d x = germ t

lemma record_still (x : G.pts ℂ) : Record d (flat x) (still x) := by
  refine ⟨move (algebraMap _ _) x,G.map_map_eq (RingHom.ext fun z => ?_) x,square (fun z => ?_) x⟩
  · rfl
  · exact ((view d).commutes z).trans (by simp [LaurentSeries.algebraMap_apply])

namespace Record

variable {d} {P Q : G.pts F} {t u : Arc G}

lemma add (h : Record d P t) (k : Record d Q u) : Record d (P+Q) (t+u) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  exact ⟨x+y,map_add ..,by rw [map_add,hx,hy,map_add]⟩

lemma sub (h : Record d P t) (k : Record d Q u) : Record d (P-Q) (t-u) := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  exact ⟨x-y,map_sub ..,by rw [map_sub,hx,hy,map_sub]⟩

lemma zero : Record d (0 : G.pts F) 0 := by simpa using record_still (G := G) d 0

lemma period (h : Record d P t) : turn (GQ.upper d) P = P := by
  obtain ⟨x,rfl,hx⟩ := h
  exact G.map_map_eq (RingHom.ext fun z => z.prop) x

lemma chart (h : Record d P t) (c : G.space.AffChart) (ht : c.contains t) :
    c.contains P ∧ ∀ r, (c.coord r P).mer.HasQ d ((c.coord r t : ℂ⟦X⟧)) := by
  obtain ⟨x,rfl,e⟩ := h
  have hx : c.contains x := (into_iff ..).mp (e.symm ▸ into c ht _)
  refine ⟨into c hx _,fun r => ?_⟩
  have k : view d (c.coord r x) = ((c.coord r t : ℂ⟦X⟧) : ℂ⸨X⸩) :=
    (footprint c hx ..).symm.trans ((congrArg (c.coord r) e).trans (footprint c ht ..))
  rw [← k]
  unfold shore
  rw [footprint c hx]
  exact reach d _

lemma of_chart (c : G.space.AffChart) (ht : c.contains t)
    (hP : c.contains P) (h : ∀ r, (c.coord r P).mer.HasQ d ((c.coord r t : ℂ⟦X⟧))) :
    Record d P t := by
  obtain ⟨x,hx,rfl⟩ := descend (a := algebraMap ℚ (basin d))
    c hP (basin d).val.toRingHom (RingHom.injective _) (fun r =>
      ⟨⟨_,(mem_basin ..).mpr (h r).period⟩,rfl⟩)
  refine ⟨x,rfl,c.eq_of_coord_eq (into c hx _) (into c ht _) (fun r =>
    (footprint c hx ..).trans (Eq.trans ?_ (footprint c ht ..).symm))⟩
  simp only [footprint c hx] at h
  exact F.qexp_eq (h r)

lemma transform (h : Record d P t) (σ : F →+* F) (τ : ℂ⟦X⟧ →+* ℂ⟦X⟧)
    {m : ℕ} [NeZero m]
    (rel : ∀ (f : F) (s : ℂ⟦X⟧), f.mer.HasQ d s → (σ f).mer.HasQ m (τ s)) :
    Record m (move σ P) (move τ t) := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains t
  obtain ⟨hP,eq⟩ := h.chart c hc
  refine of_chart c (into c hc _) (into c hP _) fun r => ?_
  rw [footprint c hc,footprint c hP]
  exact rel _ _ (eq r)

lemma unit_width (h : Record d P t) : ∃ Q, Record 1 Q t := by
  have hh : 0 < (d : ℚ)*1 := by simpa using NeZero.pos d
  have u := h.transform (F.slash (GQ.diag d 1 hh)).toRingEquiv.toRingHom
    (RingHom.id _) (m := 1) (fun f s hs => by
      change (F.slash _ _).mer.HasQ 1 s
      rw [F.mer_slash]
      have e (x) : dilate 1 x = x := by ext i; simp [dilate_coeff]
      simpa [e] using hs.diag d 1 hh (by decide : 0 < 1) 1 (by simp))
  have v : move (RingHom.id _) t = t := G.map_id t
  exact ⟨_,v ▸ u⟩

end Record

open AlgebraicGeometry (IsProper)
variable [IsProper G.scheme.hom]

lemma germ_bijective : Function.Bijective (germ (G := G)) := G.map_bijective_valuation _

lemma move_inj {A B : Type} [CommRing A] [CommRing B] {a : ℚ →+* A}
    {b : ℚ →+* B} {i : A →+* B} (hi : Function.Injective i) :
    Function.Injective (move i : G.pt a →+ G.pt b) :=
  G.space.map_injective_sep hi _

variable {d}

lemma Record.unique {P : G.pts F} {t u} (h : Record d P t) (k : Record d P u) : t = u := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,e,hy⟩ := k
  obtain rfl : y = x := move_inj (RingHom.injective _) e
  exact germ_bijective.1 (hx.symm.trans hy)

lemma Record.ext {P Q : G.pts F} {t} (h : Record d P t) (k : Record d Q t) : P = Q := by
  obtain ⟨x,rfl,hx⟩ := h
  obtain ⟨y,rfl,hy⟩ := k
  congr 1
  exact move_inj (RingHom.injective _) (hx.trans hy.symm)

def Level (P : G.pts F) (n : ℕ) :=
  ∀ γ ∈ CongruenceSubgroup.Gamma n, turn (GQ.int γ) P = P

lemma common_level {ι : Type} [Fintype ι] (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, (x i).Level n := by
  choose n hn h using fun i => (x i).level
  exact ⟨∏ i, n i,Finset.prod_pos fun _ _ => hn _,fun i =>
    (h i).mono (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩

lemma recorded (P : G.pts F) :
    ∃ (n : ℕ) (_ : NeZero n), Level P n ∧ ∃ t, Record n P t := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains P
  obtain ⟨k,w,hw⟩ := exists_generates c.finiteType
  obtain ⟨n,hn,he⟩ := common_level (fun i => c.coord (w i) P)
  let : NeZero n := ⟨hn.ne'⟩
  have h (r) : (c.coord r P).Level n :=
    coordinates c hw hc (fun x => x.Level n)
      (fun q γ _ => RingHom.congr_fun (Subsingleton.elim
        ((F.slash (GQ.int γ)).toRingEquiv.toRingHom.comp (algebraMap ℚ F))
        (algebraMap ℚ F)) q)
      (fun _ _ => F.Level.add) (fun _ _ => F.Level.mul) he r
  refine ⟨n,inferInstance,fun γ hγ => c.eq_of_coord_eq (into c hc _) hc
    (fun r => (footprint c hc ..).trans (h r γ hγ)),?_⟩
  obtain ⟨x,-,e⟩ := descend (a := algebraMap ℚ (basin n))
    c hc (basin n).val.toRingHom (RingHom.injective _) (fun r =>
      ⟨⟨_,(mem_basin ..).mpr (h r).period⟩,rfl⟩)
  obtain ⟨t,ht⟩ := germ_bijective.2 (overlook n x)
  exact ⟨t,x,e,ht.symm⟩

end BSD.Modular.Beacon

end


/-!
# Analytic interpretation of meromorphic modular maps to proper groups
-/

@[expose] public noncomputable section

namespace BSD.Modular.Beacon

open Filter Topology Common Sch GF Honda PowerSeries Auto UpperHalfPlane
open scoped LaurentSeries MatrixGroups

open AlgebraicGeometry (IsProper)

variable {G : GS ℚ} [IsProper G.scheme.hom]

def track (x : G.pts Mer) (z : ℍ) : Arc G :=
  (germ_bijective.2 (move (Mer.expansion z).toRingHom x)).choose

lemma track_germ (x : G.pts Mer) (z : ℍ) :
    germ (track x z) = move (Mer.expansion z).toRingHom x :=
  (germ_bijective.2 _).choose_spec

/-- Evaluation at z. -/
def readout (x : G.pts Mer) (z : ℍ) : G.pts ℂ := center (track x z)

namespace readout

variable {x : G.pts Mer} {z : ℍ}

lemma chart (c : G.space.AffChart) (h : c.contains (readout x z)) :
    c.contains x ∧ ∀ r, (c.coord r x).Spec z (c.coord r (readout x z)) := by
  have hc : c.contains (track x z) := (at_center ..).mp h
  have hx : c.contains x :=
    (into_iff ..).mp ((track_germ x z) ▸ into c hc _)
  refine ⟨hx,fun r => ?_⟩
  have e : Mer.expansion z (c.coord r x) = ↑(c.coord r (track x z) : ℂ⟦X⟧) :=
    (footprint c hx ..).symm.trans
      ((congrArg (c.coord r) (track_germ x z)).symm.trans (footprint c hc ..))
  have hr : (c.coord r x).Reg z := by
    rw [Mer.reg_iff,e,HahnSeries.le_orderTop_iff_forall]
    intro i hi
    rw [PowerSeries.coeff_coe,_root_.ite_eq_left (by exact_mod_cast hi)]
  refine ⟨hr,hr.coeff_zero.symm.trans ?_⟩
  unfold readout center
  rw [e,footprint c hc]
  simp [PowerSeries.coeff_coe]

lemma contains (c : G.space.AffChart) (hx : c.contains x)
    (h : ∀ r, (c.coord r x).Reg z) : c.contains (readout x z) := by
  let y : G.pts ℂ⸨X⸩ := move (Mer.expansion z).toRingHom x
  obtain ⟨t,ht,e⟩ := descend (a := C.comp (algebraMap ℚ ℂ)) c
    (show c.contains y from into c hx _) _ (IsFractionRing.injective ℂ⟦X⟧ ℂ⸨X⸩) (fun r => by
      unfold y; rw [footprint c hx]
      obtain ⟨s,k,-⟩ := LocalSeries.analytic (h r)
      exact ⟨s,((Mer.expansion_spec ..).unique (k.filter_mono nhdsWithin_le_nhds)).symm⟩)
  exact (at_center ..).mpr ((germ_bijective.1 (e.trans (track_germ x z).symm)) ▸ ht)

lemma eventually_contains (c : G.space.AffChart) (hx : c.contains x)
    {l : Filter ℍ} (h : ∀ r, ∀ᶠ z in l, (c.coord r x).Reg z) :
    ∀ᶠ z in l, c.contains (readout x z) := by
  obtain ⟨n,w,hw⟩ := exists_generates c.finiteType
  filter_upwards [eventually_all.mpr fun i => h (w i)] with z hz
  refine contains c hx (coordinates c hw hx (fun f => f.Reg z)
    (fun q => ?_) (fun _ _ => Mer.Reg.add) (fun _ _ => Mer.Reg.mul) hz)
  exact (Mer.Spec.ratCast q).reg

lemma analytic (x : G.pts Mer) (z : ℍ) :
    G.AnalyticPtAt (readout x ∘ ofComplex) (z : ℂ) := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (readout x z)
  obtain ⟨hx,e⟩ := chart c hc
  have h := eventually_contains (l := map ofComplex (𝓝 (z:ℂ))) c hx (fun r => by
    rw [eventually_map]
    filter_upwards [AnalyticAt.eventually_analyticAt (e r).reg,
      eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw ew
    unfold Mer.Reg
    dsimp only [Function.comp_apply,id] at ew
    rwa [ew])
  rw [eventually_map] at h
  exact (c.analyticPtAt_iff (by simpa)).mpr
    ⟨h,fun r => AnalyticAt.congr (e r).reg (h.mono fun _ k => ((chart c k).2 r).eq)⟩

lemma slash (x : G.pts Mer) (g : GQ) (z : ℍ) :
    readout (move (Mer.slash g).toRingEquiv.toRingHom x) z = readout x (g.real • z) := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (readout x (g.real • z))
  obtain ⟨hx,e⟩ := chart c hc
  have h : c.contains (readout (move (Mer.slash g).toRingEquiv.toRingHom x) z) :=
    contains c (into c hx _) (fun r => by
      rw [footprint c hx]
      exact (Mer.reg_slash ..).mpr (e r).reg)
  refine c.eq_of_coord_eq h hc (fun r => ((chart c h).2 r).eq.symm.trans ?_)
  rw [footprint c hx]
  exact (Mer.slash_apply ..).trans (e r).eq

end readout

/-- Analytic realization. -/
def portrait (P : G.pts F) : ℍ → G.pts ℂ :=
  readout (move F.mer.toRingHom P)

lemma portrait_analytic (P : G.pts F) (z : ℍ) :
    G.AnalyticPtAt (portrait P ∘ ofComplex) (z : ℂ) :=
  readout.analytic _ _

lemma portrait_turn (P : G.pts F) (g : GQ) (z : ℍ) :
    portrait (turn g P) z = portrait P (g.real • z) := by
  unfold portrait
  rw [← readout.slash]
  exact congrArg (fun x => readout x z) (square (fun _ => F.mer_slash ..) P)

namespace Record

open Function.Periodic

variable {P : G.pts F} {t : Arc G} {d : ℕ} [NeZero d]

lemma periodic (h : Record d P t) :
    Function.Periodic (portrait P ∘ ofComplex) (↑(d:ℝ) : ℂ) := by
  intro z
  rw [Function.comp_apply,Function.comp_apply]
  rcases lt_or_ge 0 z.im with hz|hz
  · let w : ℍ := ⟨z,hz⟩
    have e := portrait_turn P (GQ.upper d) w
    rw [h.period,Mer.upper,Rat.cast_natCast] at e
    change portrait P (ofComplex ((w:ℂ)+_)) = portrait P (ofComplex w)
    rw [show (w:ℂ)+↑(d:ℝ) = ↑((d:ℝ) +ᵥ w) by simp [add_comm]]
    simpa only [ofComplex_apply] using e.symm
  · congr 1
    exact UpperHalfPlane.ext (comp_ofComplex_of_im_le_zero _ _ _ (by simpa) hz)

lemma high (h : Record d P t) (c : G.space.AffChart) (hc : c.contains t) :
    (∀ᶠ z in atImInfty, c.contains (portrait P z)) ∧ ∀ r, ∀ᶠ (z : ℍ) in atImInfty,
      Reads ↑(c.coord r t : ℂ⟦X⟧) (qp d z) (c.coord r (portrait P z)) := by
  obtain ⟨hP,e⟩ := h.chart c hc
  have hk : ∀ᶠ z in atImInfty, c.contains (portrait P z) :=
    readout.eventually_contains c (into c hP _) (fun r => by
      rw [footprint c hP]; exact (e r).growth.reg)
  refine ⟨hk, fun r => ?_⟩
  filter_upwards [hk,(e r).reads] with z hz hr
  have eq := ((readout.chart c hz).2 r).eq
  unfold portrait
  rw [← eq,footprint c hP]
  exact hr

lemma inv_q (d : ℕ) [NeZero d] :
    let k := fun z => ofComplex (invQParam d z)
    Tendsto k (𝓝[≠] 0) atImInfty ∧ ∀ᶠ z in 𝓝[≠] 0, qp d (k z) = z := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have ht := invQParam_tendsto pos
  refine ⟨tendsto_comap_im_ofComplex.comp ht,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (tendsto_comap.eventually (eventually_gt_atTop 0))] with z hz hp
  rw [ofComplex_apply_of_im_pos hp]; exact qParam_right_inv pos.ne' hz

lemma jet_of_reads (f : ℂ → ℂ) (s : ℂ⟦X⟧) (h0 : constantCoeff s = f 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, Reads s z (f z)) :
    AnalyticAt ℂ f 0 ∧ jet f = s := by
  obtain ⟨z,hz,hr⟩ := (eventually_mem_nhdsWithin.and h).exists
  obtain ⟨g,hg,rfl⟩ := jet_exists_of_convergent (show z ≠ 0 from hz)
    ((Reads.powerSeries _).mp hr).summable
  have e : g =ᶠ[𝓝 0] f := by
    filter_upwards [eventually_nhdsWithin_iff.mp h,jet_reads hg] with w hw hg
    rcases eq_or_ne w 0 with rfl|hne
    · simpa using h0
    · exact hg.unique (hw hne)
  exact ⟨hg.congr e,jet_congr e.symm⟩

lemma cusp (h : Record d P t) :
    ∃ f, Stamp G f t ∧ f 0 = center t ∧ ∀ z, portrait P z = f (qp d z) := by
  classical
  let f (w : ℂ) := if w = 0 then center t else portrait P (ofComplex (invQParam d w))
  have f0 : f 0 = center t := _root_.ite_eq_left rfl
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains t
  have hc0 : c.contains (f 0) := by rwa [f0,at_center]
  obtain ⟨inv,right⟩ := inv_q d
  obtain ⟨chart,reads⟩ := h.high c hc
  have k (r) := jet_of_reads (fun w => c.coord r (f w)) (c.coord r t)
    (by rw [f0]; exact (footprint c hc ..).symm) (by
      filter_upwards [self_mem_nhdsWithin, right, inv.eventually (reads r)]
        with z hz e hr
      unfold f; rw [_root_.ite_eq_right (show z ≠ 0 from hz)]
      rwa [e] at hr)
  refine ⟨f,Stamp.of_chart ((c.analyticPtAt_iff hc0).mpr
    ⟨?_,fun r => (k r).1⟩) c hc0 hc (fun r => (k r).2.symm), f0, fun z => ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp (inv.eventually chart)] with z hz
    rcases eq_or_ne z 0 with rfl|ne
    · exact hc0
    · simpa [f,ne] using hz ne
  · obtain ⟨m,e⟩ := qParam_left_inv_mod_period
      (show (d:ℝ) ≠ 0 by exact_mod_cast NeZero.ne d) z
    unfold f; rw [_root_.ite_eq_right (qp_ne _),qp,e]
    simpa using (h.periodic.int_mul m z).symm

end Record

/-! ### The converse uniqueness of stamps -/

lemma generators_ext {R A : Type} [CommRing R] [CommRing A] {X : Sch R}
    (c : X.AffChart) {ι : Type} {w : ι → c.S} (hw : Generates c.a w)
    {a : R →+* A} {x y : X.pt a} (hx : c.contains x) (hy : c.contains y)
    (h : ∀ i, c.coord (w i) x = c.coord (w i) y) : x = y := by
  simp only [c.coord_of_contains hx,c.coord_of_contains hy] at h
  rw [← c.app_liftPt hx,← c.app_liftPt hy]
  exact congrArg _ (hw.injective_evalCoords (funext h))

lemma stamp_germ {f g : ℂ → G.pts ℂ} {t} (h : Stamp G f t)
    (k : Stamp G g t) : f =ᶠ[𝓝 0] g := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (center t)
  have a : c.contains (f 0) := (show center t = _ from h.center _) ▸ hc
  have b : c.contains (g 0) := (show center t = _ from k.center _) ▸ hc
  obtain ⟨eu,au⟩ := (c.analyticPtAt_iff a).mp h.analytic
  obtain ⟨ev,av⟩ := (c.analyticPtAt_iff b).mp k.analytic
  have e (r) := jet_eq (au r) (av r)
    (((h.chart c a).2 r).symm.trans ((k.chart c b).2 r))
  obtain ⟨n,w,hw⟩ := exists_generates c.finiteType
  filter_upwards [eu,ev,eventually_all.mpr fun i => e (w i)]
    with z hz kz he using generators_ext c hw hz kz he

end BSD.Modular.Beacon

end
end OAI.NumberTheory.BirchSwinnertonDyer
