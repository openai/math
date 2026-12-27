module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize.Chart

@[expose] public section
noncomputable section

/-!
Bounds on a direction in every finite horizontal window. The spectral laws.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize
open Filter Topology
open scoped RealInnerProductSpace

variable {A : Type} [CommRing A] {p : Prism A} {P Q : Page} {U V : Cell} {e : Axis}

/-- With the sign convention of slopes: modes in the positive half-space. -/
def Cone (P : Page) (d : Plane) (x : p.nonnegative e) : Prop :=
  ∀ u, Hit p P x u → mark u (Base.plane e) < ⊤ → 0 ≤ mark u d

variable {d d' : Plane} {x : p.nonnegative e} {a t : ℝ} {l l' : Line}

lemma Cone.lower (h : Cone P d x) (ht : 0 < t) : p.Lower P d 0 (lo t x).val := by
  rw [lo_pos x P ht]
  intro b hb _
  rw [p.proj_proj]
  by_contra nz
  obtain ⟨u,g,m⟩ := Hit.extract_single nz
  obtain ⟨m1,m2⟩ := Filter.inter_mem_iff.mp m
  have v := h u g ((mark.cut_bound ht.ne' m2).trans_lt (EReal.coe_lt_top _))
  have v' := v.trans (mark.cut_bound hb.ne m1)
  exact hb.not_ge (by exact_mod_cast v')

lemma cone_of_lower (h : ∀ t : ℝ, 0 < t → p.Lower P d 0 (lo t x).val) :
    Cone P d x := by
  intro u hu hr
  obtain ⟨t,ht,-⟩ := EReal.exists_between_coe_real (max_lt (show (0:EReal) < ⊤ by simp) hr)
  obtain ⟨t0,ht⟩ := max_lt_iff.mp ht
  have tp : 0 < t := by exact_mod_cast t0
  specialize h t tp
  rw [lo_pos x P tp] at h
  by_contra! bad
  obtain ⟨b,hb,b0⟩ := EReal.exists_between_coe_real bad
  have bn : b < 0 := by exact_mod_cast b0
  have z := h b bn bn.ne
  rw [p.proj_proj] at z
  exact hu _ (inter_mem (mark.cut_mem bn.ne hb) (mark.cut_mem tp.ne' ht)) z

lemma Cone.transfer (h : Cone P d x) (eq : P.place (-d) = Q.place (-d')) :
    Cone Q d' x := cone_of_lower fun _ tp => (h.lower tp).transfer eq

lemma cone_iff (eq : P.place (-d) = Q.place (-d')) :
    Cone P d x ↔ Cone Q d' x := ⟨(·.transfer eq),(·.transfer eq.symm)⟩

lemma lo_band (x : p.nonnegative e) (P) (ht : 0 < t) :
    (lo t x).val = p.proj P (.band e (-t) t) x := by
  have g := ((p.lower_page e P).mp x.2).full (neg_neg_of_pos ht) (neg_ne_zero.mpr ht.ne')
  rw [lo_pos x P ht,Cell.band,Cell.slab,inf_comm, ← p.proj_proj,g]

lemma cone_window :
    Cone P d x ↔ ∀ t : ℝ, 0 < t → ∀ b : ℝ, b < 0 →
      p.proj P (.cut d b ⊓ .band e (-t) t) x = 0 := by
  constructor
  · intro h t tp b bn
    rw [← p.proj_proj, ← lo_band x P tp]
    exact h.lower tp b bn bn.ne
  · intro h
    exact cone_of_lower fun t tp b bn _ => by rw [lo_band x P tp, p.proj_proj, h t tp b bn]

lemma cone_mode (f : Fits P {l}) :
    Cone P d x ↔ ∀ (z) (u), Mode {l} x z P u → 0 ≤ mark u d := by
  constructor
  · exact fun h _ _ m => h _ m.hit (by rw [m.r]; exact EReal.coe_lt_top _)
  · intro h u g k
    obtain ⟨z,m⟩ := mode_of_hit (x := x) (compat_singleton l) f g k
    exact h _ _ m

lemma below_iff (f : Fits P {l}) :
    Below l x a ↔ Cone P (slope e l.axis a) x := by
  rw [cone_mode f]
  have eq z u (m : Mode {l} x z P u) :
      0 ≤ mark u (slope e l.axis a) ↔ ((a*z.r : ℝ) : EReal) ≤ z.s l := by
    rw [m.slope_val (l := l) rfl,EReal.le_sub_iff_add_le,zero_add] <;> simp [-EReal.coe_mul]
  constructor
  · exact fun h _ _ m => (eq _ _ m).mpr (h _ ⟨_,_,m⟩)
  · intro h z hz
    obtain ⟨u,m⟩ := mode_on hz f
    exact (eq _ _ m).mp (h _ _ m)

lemma above_iff (f : Fits P {l}) :
    Above l x a ↔ Cone P (-slope e l.axis a) x := by
  rw [cone_mode f]
  have eq z u (m : Mode {l} x z P u) :
      0 ≤ mark u (-slope e l.axis a) ↔ z.s l ≤ ((a*z.r : ℝ) : EReal) := by
    rw [mark.neg,m.slope_val (l := l) rfl,EReal.neg_nonneg,EReal.sub_le_iff_le_add,zero_add]
      <;> simp [-EReal.coe_mul]
  constructor
  · exact fun h _ _ m => (eq _ _ m).mpr (h _ ⟨_,_,m⟩)
  · intro h z hz
    obtain ⟨u,m⟩ := mode_on hz f
    exact (eq _ _ m).mp (h _ _ m)

lemma below_rev : Below l.rev x (-a) ↔ Above l x a := by
  rw [below_iff (fits_sheet l.rev),above_iff (fits_sheet l)]
  apply cone_iff
  rw [Line.rev_axis,neg_neg]
  exact rev_slope_place rfl _ _

lemma below_transfer (h : Below l x a) (i : l'.axis = l.axis)
    (n : l'.line.neg = l.line.neg) : Below l' x a := by
  rw [below_iff (fits_sheet l)] at h
  rw [below_iff (fits_sheet l'),i]
  exact h.transfer (neg_slope_place n.symm _ _)

instance : Spectral (p.nonnegative e) where
  live_compat := by rintro _ _ _ ⟨_,_,m⟩; exact m.compat
  live_nonneg := r_nonneg
  live_zero := live_zero
  live_one := by
    rintro _ _ ⟨_,_,m⟩
    exact_mod_cast m.r.symm.trans (Hit.of_one m.hit _)
  live_neg := by
    rintro _ _ _ ⟨_,_,m⟩
    exact m.replace (Hit.of_neg m.hit)
  live_add := by
    rintro _ _ _ _ ⟨_,_,m⟩
    exact (Hit.of_add m.hit).imp m.replace m.replace
  live_mul := live_mul
  live_restrict := by
    rintro _ _ _ _ s ⟨_,_,m⟩
    exact ⟨_,_,Set.InjOn.mono s m.compat,fits_of_sub m.fits s,m.hit,m.r,fun _ hl => m.s _ (s hl)⟩
  live_congr := by
    rintro _ _ _ _ ⟨_,_,m⟩ r s
    exact ⟨_,_,m.compat,m.fits,m.hit,by rw [m.r,r],fun _ hl => (m.s _ hl).trans (s hl)⟩
  live_extend := live_extend
  lo_lo := lo_lo
  lo_up := lo_up
  lo_eq_zero := lo_eq_zero
  live_lo := live_lo
  live_upper := live_upper
  live_of_up := live_of_up
  live_up_bound := live_up_bound
  live_down_bound := live_down_bound
  below_rev := below_rev
  below_transfer := below_transfer

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize
