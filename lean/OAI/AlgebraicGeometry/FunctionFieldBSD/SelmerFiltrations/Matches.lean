module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Pair
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Point

/-!
# Principal congruence relations
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence DualNumber

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

variable {R D : Type} [CommRing R] [CommRing D]

abbrev ideal (w : R) := Ideal.span {w}
abbrev cut (w : R) := Ideal.Quotient.mk (ideal w)

lemma cut_surj (w : R) : Function.Surjective (cut w) := Ideal.Quotient.mk_surjective
lemma cut_eq_zero {w x : R} : cut w x = 0 ↔ w ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma cut_self (w : R) : cut w w = 0 := cut_eq_zero.mpr dvd_rfl

lemma cut_factor (g : R →+* D) {w : R} (hg : g w = 0) : ∃ f : _ →+* D, f.comp (cut w) = g :=
  ⟨Ideal.Quotient.lift _ g (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (show w ∈ RingHom.ker g from hg))), rfl⟩

lemma cut_nontrivial {w : R} (hw : ¬ IsUnit w) : Nontrivial (R ⧸ ideal w) :=
  Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hw)

variable {S : Scheme.{0}} (G : AGp S) (s : S.pt R)

/-- Principal congruence subgroup. -/
def U (w : R) : AddSubgroup (G.pt s) :=
  (G.map (cut w) (show s.map _ = _ from rfl)).ker

variable {G s} {w a : R} {x : G.pt s} {v : G.Tan s}

lemma mem_U : x ∈ U G s w ↔ G.map (cut w) rfl x = 0 := Iff.rfl

lemma zero_of_mem_U (h : x ∈ U G s w) (g : R →+* D) (hg : g w = 0)
    {s' : S.pt D} (e : s.map g = s') : G.map g e x = 0 := by
  obtain ⟨f,rfl⟩ := cut_factor g hg
  rw [← AGp.map_map _ (show s.map (cut w) = _ from rfl) f (by simpa [Scheme.pt.map_map] using e),
    mem_U.mp h, map_zero]

lemma U_mono (h : a ∣ w) : U G s w ≤ U G s a :=
  fun _ hx => zero_of_mem_U hx _ (cut_eq_zero.mpr h) rfl

lemma Ends.mem {y} (e : Ends (w := w) y x) : x ∈ U G s w := by
  rw [mem_U, ← e.stop, ← (G.map (s := s) (cut w) rfl).map_zero, ← e.start,
    AGp.map_map, AGp.map_map]
  apply DFunLike.congr_fun
  apply AGp.map_congr
  ext; simp

lemma Matches.mem (m : Matches w x v) : x ∈ U G s w := by
  obtain ⟨_, e, _⟩ := m; exact e.mem

lemma Matches.neg (m : Matches w x v) : Matches w (-x) (-v) := by
  simpa using (Matches.zero w).sub m

lemma Matches.add (m : Matches w x v) {x' : G.pt s} {v'}
    (m' : Matches w x' v') : Matches w (x+x') (v+v') := by simpa using m.sub m'.neg

lemma Direction.of_cut {y : G.pt (interval s w)}
    (h : G.map _ (interval_tangent _ (cut_self w) rfl) y =
      (G.tanMap (cut w) rfl v).pt) :
    Direction y v := by
  intro T _ g hg s' e
  obtain ⟨f,rfl⟩ := cut_factor g hg
  rw [← AGp.tanMap_tanMap (s := s) (s'' := s') (cut w) rfl f
      (by rw [Scheme.pt.map_map, e]),
    AGp.pt_tanMap, ← h, AGp.map_map]
  rfl

lemma Matches.change (m : Matches w x v) {v' : G.Tan s}
    (e : G.tanMap (cut w) rfl v = G.tanMap (cut w) rfl v') :
    Matches w x v' := by
  obtain ⟨y, h, d⟩ := m
  exact ⟨y, h, Direction.of_cut ((d _ (cut_self w) rfl).trans (congrArg AGp.Tan.pt e))⟩

/-- Pair map sending e ↦ ae. -/
def Pair.scaleMap (g : R →+* D) {w' : D} (a : D) (h : g w = w' * a) :
    Pair w →+* Pair w' where
  toFun z := ⟨g z.re, a * g z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext
    · exact map_one g
    · change a * g 0 = 0; simp
  map_add' := by intros; ext <;> simp [mul_add]
  map_mul' := by intros; ext <;> simp [h]; ring

lemma Pair.scaleMap_apply (g : R →+* D) {w' : D} (a : D) (h : g w = w' * a) (z : Pair w) :
    Pair.scaleMap g a h z = ⟨g z.re, a * g z.im⟩ := rfl

def Pair.scale (w a : R) : Pair (w*a) →+* Pair w :=
  Pair.scaleMap (.id _) a rfl

@[simp] lemma Pair.scale_apply (w a : R) (z : Pair (w*a)) :
    Pair.scale w a z = ⟨z.re, a * z.im⟩ := rfl

lemma interval_scale (s : S.pt R) (w a : R) :
    (interval s (w*a)).map (Pair.scale w a) = interval s w := by
  rw [interval,interval, Scheme.pt.map_map]
  congr 1
  ext <;> simp

lemma Matches.scale (m : Matches (w*a) x v) : Matches w x (a • v) := by
  obtain ⟨y, e, d⟩ := m
  refine ⟨G.map _ (interval_scale s w a) y, ⟨?_,?_⟩, ?_⟩
  · rw [AGp.map_map]; exact e.start
  · rw [← e.stop, AGp.map_map]
    apply DFunLike.congr_fun; apply AGp.map_congr
    ext; simp [mul_assoc]
  · intro T _ g hg t h
    rw [map_smulₛₗ, AGp.Tan.pt_smul, ← d g (by rw [map_mul,hg,zero_mul]) h,
      AGp.map_map, AGp.map_map]
    apply DFunLike.congr_fun; apply AGp.map_congr
    ext z
    · rfl
    · change g (a * z.im) = g a * g z.im
      exact map_mul g _ _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth
