module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.ZeroSections.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.LocalZeros.SimpleZeros

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel

open BSDSpec.P8.VII BSD.Common Classes ZeroSections LocalZeros
open CategoryTheory Polynomial

set_option autoImplicit false

variable {K : Type} [Field K] (m : JModel K)
variable {S T : Type} [CommRing S] [CommRing T] {a : K →+* S} {b : K →+* T}
variable {F : Type} [Field F] [IsAlgClosed F] [Healthy F] {f : K →+* F}

abbrev ab (a : K →+* S) (p : Cpt S) : m.G.pt a := m.α.app a p

lemma map_ab (i : S →+* T) (w : i.comp a = b) (p : Cpt S) :
    m.G.map i w (m.ab a p) = m.ab b (p.map i) :=
  (m.α.naturality i w p).symm

lemma iso_ab (f : K →+* F) (p : Cpt F) :
    m.iso f (m.ab f p) = pt p := m.α_iso f p

attribute [local instance] Sch.Aff.scheme

lemma exists_U : ∃ c : m.G.space.AffChart, c.opens = m.chart.scheme.left.opensRange :=
  Sch.exists_affChart_opens _ (AlgebraicGeometry.isAffineOpen_opensRange _)

def U : m.G.space.AffChart := m.exists_U.choose

/-- Read the pair of a point in the chart. -/
def HasPair (x : m.G.pt a) (d : PairPt S) : Prop := m.chart.app a d = x

lemma chart_iff (x : m.G.pt a) : m.U.contains x ↔ ∃ d, m.HasPair x d := by
  rw [Sch.AffChart.contains, U, m.exists_U.choose_spec]
  exact (m.chart.range_app_of_open x).symm

lemma hasPair_field (x : m.G.pt f) (d : PairPt F) :
    m.HasPair x d ↔ d.toClass = m.iso f x := by
  rw [← m.chart_iso f d, EmbeddingLike.apply_eq_iff_eq]
  rfl

lemma contains (x : m.G.pt f) :
    m.U.contains x ↔ size (m.iso f x) = 2 := by
  rw [m.chart_iff, ← PairPt.range_toClass]
  exact exists_congr (m.hasPair_field x)

instance [Healthy K] : Nontrivial m.U.S :=
  let f := algebraMap K (AlgebraicClosure K)
  have := Healthy.map f
  let p := Cpt.seed (AlgebraicClosure K)
  have h := (m.contains (m.ab f p + m.ab f p)).mpr (by
    rw [map_add, iso_ab, size_pair ((flip_ne one_ne_zero).symm)])
  (m.U.lift h).domain_nontrivial

variable {m}

lemma HasPair.map {x : m.G.pt a} {d : PairPt S} (h : m.HasPair x d)
    (i : S →+* T) (w : i.comp a = b) : m.HasPair (m.G.map i w x) (d.map i) :=
  h ▸ m.chart.naturality i w d

lemma pair_lift [IsLocalRing S] [IsLocalRing T] {x : m.G.pt a} {d : PairPt T}
    (i : S →+* T) [IsLocalHom i] (w : i.comp a = b)
    (h : m.HasPair (m.G.map i w x) d) : ∃ e, m.HasPair x e ∧ e.map i = d := by
  have c := (m.chart_iff _).mpr ⟨_, h⟩
  obtain ⟨e, he⟩ := (m.chart_iff x).mp ((m.U.contains_map_local_iff _ i w).mp c)
  exact ⟨e, he, m.chart.app_injective_of_mono b ((he.map i w).trans h.symm)⟩

lemma size_pair_x {p q : Cpt F} (h : p.x ≠ q.x) :
    (pt p + pt q).size = 2 :=
  size_pair (fun e => h (show p.flip.x = _ from congrArg Cpt.x e.symm))

lemma rep_pair {p q : Cpt F} (h : (pt p + pt q).size = 2) :
    (pt p + pt q).rep = {p} + {q} := by
  rw [pt, pt, ← map_add] at *
  exact rep_eq_of_size (by rw [h]; simp)

/-- If on the boundary after adding a point, the pair
must feature its opposite. -/
lemma boundary_pair {x : Classes F} (hx : x.size = 2)
    {p : Cpt F} (h : (pt p + x).size ≠ 2) :
    ∃ q, x = pt p.flip + pt q := by
  rw [pt_flip]
  rcases boundary h with e | ⟨q,e⟩
  · rw [eq_neg_of_add_eq_zero_right e] at hx
    simp at hx
  · exact ⟨q, by rw [← e, neg_add_cancel_left]⟩

lemma pair_uv {d : PairPt F} {p q : Cpt F}
    (h : d.toClass = pt p + pt q) :
    d.u = (X - C p.x) * (X - C q.x) ∧ d.v.eval p.x = p.y := by
  have hr : d.toClass.rep = {p} + {q} := by
    rw [h, rep_pair (by rw [← h, d.toClass_size])]
  constructor
  · rw [← d.rep_poly, hr, fiberPoly_add, fiberPoly_singleton, fiberPoly_singleton]
  · exact packet_y d.divides (by rw [← d.toClass_rep, hr]; simp)

/-- Add a curve point to a reduced lift. -/
lemma lift_point [IsReduced S] [IsLocalRing T] (b : S →+* T) (p : Cpt T) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsReduced R)
      (i : S →+* R) (j : R →+* T) (_ : IsLocalHom j) (p' : Cpt R),
      j.comp i = b ∧ p'.map j = p := by
  have := probe_iso (curve.universal S)
  have := (AlgebraicGeometry.affine_isReduced_iff (.of (Coord S))).mpr Coord.reduced
  have := AlgebraicGeometry.isReduced_of_isOpenImmersion
    (inv ((curve S).probe (f := algebraMap S _) (Coord.univ S)))
  let q := (curve S).support (f := b) p
  obtain ⟨j,w,e,u⟩ := Sch.exists_map_localPt_of_eq (show (curve S).support (f := b) p = q from rfl)
  have : IsReduced ((curve S).stalk q) :=
    inferInstanceAs (IsReduced ((curve S).scheme.left.presheaf.stalk q))
  exact ⟨_, _, inferInstance, this, _, j, u, _, w, e⟩

variable [Healthy K]

lemma pair_sum_red [IsReduced S] {p q : Cpt S} {d : PairPt S}
    (h : m.HasPair (m.ab a p + m.ab a q) d) :
    d.u = (X - C p.x) * (X - C q.x) ∧ d.v.eval p.x = p.y := by
  have e {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : S →+* Ω) :
      d.u.map i = ((X - C p.x) * (X - C q.x)).map i ∧
      i (d.v.eval p.x) = i p.y := by
    have := Healthy.map (i.comp a)
    have h' := h.map i rfl
    rw [map_add, map_ab, map_ab, hasPair_field, map_add, iso_ab, iso_ab] at h'
    simpa [eval_map_apply] using pair_uv h'
  constructor
  · ext n
    rw [← sub_eq_zero]
    refine ac_test fun i => ?_
    rw [map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, (e i).1]
  · rw [← sub_eq_zero]
    exact ac_test fun i => by rw [map_sub, sub_eq_zero]; exact (e i).2

lemma pair_sum [IsLocalRing S] {p q : Cpt S} {d : PairPt S}
    (h : m.HasPair (m.ab a p + m.ab a q) d) :
    d.u = (X - C p.x) * (X - C q.x) ∧ d.v.eval p.x = p.y := by
  obtain ⟨_, _, _, _, i, j, _, p, rfl, rfl⟩ := lift_point a p
  obtain ⟨_, _, _, _, k, l, _, q, rfl, rfl⟩ := lift_point j q
  obtain ⟨d', hd, rfl⟩ := pair_lift
    (x := m.ab (k.comp i) (p.map k) + m.ab _ q) l rfl (by
      rw [map_add, map_ab, map_ab]
      exact h)
  obtain ⟨u,v⟩ := pair_sum_red hd
  rw [PairPt.map_u, u, PairPt.map_v]
  change _ ∧ (d'.v.map l).eval (l (p.map k).x) = l (p.map k).y
  rw [eval_map_apply, v]
  simp

variable {L : LineBundle m.G.space} {s : L.Section} (B : Boundary m.U s)
include B

omit [Healthy K] in
lemma zero_iff (x : m.G.pt f) :
    s.app x = 0 ↔ size (m.iso f x) ≠ 2 := by
  rw [B.field, m.contains]

omit [Healthy K] in
lemma incident_field {x : m.G.pt f} (hx : s.app x = 0)
    {p : Cpt F} {d : PairPt F} (h : m.HasPair (x - m.ab f p) d) :
    d.u.eval p.x = 0 ∧ d.v.eval p.x = -p.y := by
  rw [hasPair_field, map_sub, iso_ab] at h
  obtain ⟨q, hq⟩ := boundary_pair d.toClass_size (p := p) (by
    rw [h, add_sub_cancel]
    exact (zero_iff B _).mp hx)
  obtain ⟨u,v⟩ := pair_uv hq
  exact ⟨by simp [u], v⟩

lemma incident_red [IsReduced S] {x : m.G.pt a} (hx : s.app x = 0)
    {p : Cpt S} {d : PairPt S} (h : m.HasPair (x - m.ab a p) d) :
    d.u.eval p.x = 0 ∧ d.v.eval p.x = -p.y := by
  have e {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : S →+* Ω) :
      i (d.u.eval p.x) = 0 ∧ i (d.v.eval p.x) = -i p.y := by
    have := Healthy.map (i.comp a)
    have h' := h.map i rfl
    rw [map_sub, map_ab] at h'
    simpa [eval_map_apply] using incident_field B (section_zero_map s hx i rfl) h'
  refine ⟨ac_test fun i => (e i).1, ?_⟩
  rw [← sub_eq_zero]
  exact ac_test fun i => by rw [map_sub, map_neg, sub_eq_zero]; exact (e i).2

/-- Scheme-theoretic incidence, by lifting to reduced local rings. -/
lemma incident [IsLocalRing S] {x : m.G.pt a} (hx : s.app x = 0)
    {p : Cpt S} {d : PairPt S} (h : m.HasPair (x - m.ab a p) d) :
    d.u.eval p.x = 0 ∧ d.v.eval p.x = -p.y := by
  obtain ⟨_, _, _, _, b, y, j, _, rfl, rfl, hy⟩ := B.lift x hx
  obtain ⟨_, _, _, _, k, l, _, p, rfl, rfl⟩ := lift_point j p
  obtain ⟨d', hd, rfl⟩ := pair_lift
    (x := m.G.map k rfl y - m.ab _ p) l rfl (by
      rw [map_sub, map_ab, m.G.map_map]
      exact h)
  obtain ⟨u,v⟩ := incident_red B (section_zero_map s hy k rfl) hd
  simp [eval_map_apply, u, v]

omit B in
lemma contains_pair [IsLocalRing S] {p q : Cpt S} (u : IsUnit (p.x - q.x)) :
    m.U.contains (m.ab a p + m.ab a q) := by
  let i := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField S))).comp
    (IsLocalRing.residue S)
  have := Healthy.map (i.comp a)
  rw [← Sch.AffChart.contains_map_local_iff m.U _ i rfl]
  change m.U.contains (m.G.map _ _ _)
  rw [map_add, map_ab, map_ab, m.contains, map_add, iso_ab, iso_ab]
  exact size_pair_x (sub_ne_zero.mp (by simpa using (u.map i).ne_zero))

lemma transverse [IsLocalRing S] (p q r : Cpt S) (u : IsUnit (p.x - q.x))
    (v : IsUnit (r.x - q.x)) (hx : s.app ((m.ab a p + m.ab a q) + m.ab a r) = 0) :
    r = p.flip := by
  obtain ⟨d, h⟩ := (m.chart_iff _).mp (contains_pair v)
  obtain ⟨w,v⟩ := incident B hx (p := p) (d := d) (by
    rw [add_right_comm, add_assoc, add_sub_cancel_left]
    exact h)
  obtain ⟨w',v'⟩ := pair_sum h
  simp only [w', eval_mul, eval_sub, eval_X, eval_C] at w
  have e : p.x = r.x := sub_eq_zero.mp (u.mul_right_cancel (by rw [zero_mul, w]))
  rw [e, v'] at v
  exact Cpt.ext e.symm v

def shifted (z : m.G.pt f) : curve F ⟶ (m.G.bc f).space :=
  (m.α.bc f) ≫ (m.G.bc f).translate z

omit [IsAlgClosed F] in
lemma tangent_nonzero {p q : Cpt F} (h : p.x ≠ q.x) :
    ((s.bc f).pull (shifted (m.ab f p + m.ab f q))).app
      (f := algebraMap F (DualNumber F)) (tangent p.flip) ≠ 0 := by
  let i := algebraMap F (DualNumber F)
  let j := i.comp f
  have := local_dual (K := F)
  change s.app (m.ab j (tangent p.flip) + m.G.map i rfl (m.ab f p + m.ab f q)) ≠ 0
  rw [map_add, map_ab, map_ab, add_comm]
  intro hx
  apply tangent_ne p.flip
  rw [show p.flip.map i = (p.map i).flip by ext <;> simp]
  refine transverse B _ _ _ ?_ ?_ hx
  · rw [Cpt.map_x, Cpt.map_x, ← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map i
  · rw [← isUnit_map_iff (red F), map_sub, ← Cpt.map_x, tangent_red]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)

omit B [Healthy K] in
lemma support_pair {p q r : Cpt F} (h : p.x ≠ q.x) :
    size (pt r + (pt p + pt q)) ≠ 2 ↔ r ∈ ({p.flip} : Multiset (Cpt F)) + {q.flip} := by
  simp only [Multiset.mem_add, Multiset.mem_singleton]
  constructor
  · intro hh
    have hs := size_pair_x h
    obtain ⟨t,ht⟩ := boundary_pair hs hh
    have e := rep_pair hs
    rw [ht] at hs e
    rw [rep_pair hs] at e
    have : r.flip ∈ ({p} : Multiset (Cpt F)) + {q} := by rw [← e]; simp
    simp at this
    rcases this with rfl | rfl <;> simp
  · rintro (rfl|rfl)
    · simp [← add_assoc]
    · rw [add_comm (pt p)]
      simp [← add_assoc]

theorem zeros_shifted (f : K →+* F) {p q : Cpt F} (h : p.x ≠ q.x) :
    Simple ((s.bc f).pull (shifted (m.ab f p + m.ab f q)))
      ({p.flip} + {q.flip}) where
  nodup := by
    simp
    exact fun e => h (show p.flip.x = q.flip.x from congrArg Cpt.x e)
  points r := by
    change s.app (m.ab f r + m.G.map (.id F) rfl (m.ab f p + m.ab f q)) = 0 ↔ _
    rw [zero_iff B]
    erw [m.G.map_id, map_add, map_add, iso_ab, iso_ab, iso_ab]
    exact support_pair h
  simple r hr := by
    simp at hr
    rcases hr with rfl|rfl
    · exact tangent_nonzero B h
    · rw [add_comm]
      exact tangent_nonzero B h.symm

def General (z : m.G.pt f) : Prop :=
  ∃ p q : Cpt F, p.x ≠ q.x ∧ m.ab f p + m.ab f q = z

theorem separate {z w : m.G.pt f} (hz : General z) (hw : General w)
    (e : (shifted z).pullCls (L.bc f).cl = (shifted w).pullCls (L.bc f).cl) :
    z = w := by
  obtain ⟨p,q,h,rfl⟩ := hz
  obtain ⟨p',q',h',rfl⟩ := hw
  obtain ⟨i⟩ := LineBundle.cl_eq.mp e.symm
  have eq := LocalZeros.compare (zeros_shifted B f h) (zeros_shifted B f h') i
  rw [map_add, map_add] at eq
  change pt p.flip + pt q.flip = pt p'.flip + pt q'.flip at eq
  simp only [pt_flip, ← neg_add, neg_inj] at eq
  apply (m.iso f).injective
  simpa only [map_add, iso_ab]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel
