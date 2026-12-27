module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Prism.Mute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize.Hit

@[expose] public section
noncomputable section

/-!
Marking a chart; spectral structure of the nonnegative subring.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize
open Filter Topology
open scoped RealInnerProductSpace

variable {A : Type} [CommRing A] {p : Prism A} {P Q : Page} {U V : Cell} {e : Axis}

variable {L M : Set Line} {l : Line}

/-- A page realizing the chart. -/
def Fits (P : Page) (L : Set Line) := ∀ l ∈ L, P l.axis = l.line

lemma fits_of_sub (h : Fits P M) (g : L ⊆ M) : Fits P L :=
  fun l hl => h l (g hl)

lemma exists_fits (h : Compat L) : ∃ P, Fits P L := by
  classical
  choose P hP using (show ∀ i, ∃ l', ∀ l ∈ L, l.axis = i → l.line = l' from by
    intro i
    by_cases g : ∃ l ∈ L, l.axis = i
    · obtain ⟨l,hl,e⟩ := g
      exact ⟨l.line, fun _ hm a => congrArg _ (h hm hl (a.trans e.symm))⟩
    · exact ⟨default, fun l hl a => (g ⟨l,hl,a⟩).elim⟩)
  exact ⟨P,fun l hl => (hP _ _ hl rfl).symm⟩

def sheet (l : Line) : Page := fun _ => l.line

lemma fits_sheet (l : Line) : Fits (sheet l) {l} := by
  simp [Fits,sheet]

def axis (i : Fin 7) : Plane := WithLp.toLp 2 (0, PiLp.single 2 i 1)

def slope (e : Axis) (i : Fin 7) (a : ℝ) : Plane :=
  (-a) • Base.plane e + axis i

variable {i : Fin 7}

lemma slope_place (h : (P i).pos = (Q i).pos) (e a) :
    P.place (slope e i a) = Q.place (slope e i a) := by
  refine Space.ext rfl (PiLp.ext fun j => ?_)
  by_cases g : j = i <;> norm_num [slope,axis,g,TLine.place,h]

lemma neg_slope_place (h : (P i).neg = (Q i).neg) (e a) :
    P.place (-slope e i a) = Q.place (-slope e i a) := by
  refine Space.ext rfl (PiLp.ext fun j => ?_)
  by_cases g : j = i <;> norm_num [slope,axis,g,TLine.place,h]

lemma rev_slope_place (h : (P i).neg = (Q i).pos) (e a) :
    P.place (-slope e i (-a)) = Q.place (slope e i a) := by
  refine Space.ext (by simp [slope,axis]) (PiLp.ext fun j => ?_)
  by_cases g : j = i <;> norm_num [slope,axis,g,TLine.place,h]

/-- Spectrum of elements with nonnegative horizontal frequencies. -/
def pj (P : Page) (U : Cell) : p.nonnegative e →+ p.nonnegative e where
  toFun x := ⟨p.proj P U x, Prism.Lower.horiz_proj x.2 P U⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

structure Mode (L : Set Line) (x : p.nonnegative e) (z : Tone)
    (P : Page) (u : Ultrafilter Plane) : Prop where
  compat : Compat L
  fits : Fits P L
  hit : Hit p P x u
  r : mark u (Base.plane e) = z.r
  s (l : Line) (hl : l ∈ L) : mark u (axis l.axis) = z.s l

instance : Spectra (p.nonnegative e) where
  Live L x z := ∃ P u, Mode L x z P u
  lo t := if 0 < t then pj default (.cut (Base.plane e) t) else 0
  up l a δ := pj (sheet l) (.cut (-slope e l.axis a) (-δ))

variable {x y : p.nonnegative e} {z : Tone} {u : Ultrafilter Plane}

lemma mode_on (h : Live L x z) (g : Fits Q L) :
    ∃ v, Mode L x z Q v := by
  obtain ⟨P,u,m⟩ := h
  obtain ⟨v,b,k⟩ := m.hit.turn Q
  refine ⟨v,m.compat,g,b, ?_, fun l hl => ?_⟩
  · rw [k _ (by simp) (by rw [← Base.plane.map_neg]; simp only [Pages.place_ofBase]), m.r]
  · have a : P l.axis = Q l.axis := (m.fits _ hl).trans (g _ hl).symm
    have c := slope_place (congrArg TLine.pos a) e 0
    have d := neg_slope_place (congrArg TLine.neg a) e 0
    simp [slope] at c d
    rw [k _ c d,m.s l hl]

lemma Mode.slope_val (m : Mode L x z P u) (hl : l ∈ L) (a : ℝ) :
    mark u (slope e l.axis a) = z.s l - ((a*z.r : ℝ) : EReal) := by
  rw [slope, mark.affine _ _ m.r, m.s l hl, neg_mul,EReal.coe_neg]
  exact add_comm _ _

lemma Mode.replace (m : Mode L x z P u) (h : Hit p P y u) : Live L y z :=
  ⟨P,u,m.compat,m.fits,h,m.r,m.s⟩

lemma hit_nonneg (x : p.nonnegative e) (h : Hit p P x u) :
    0 ≤ mark u (Base.plane e) :=
  h.cone_lower fun t ht => (p.lower_page e P).mp x.2 t ht ht.ne

lemma r_nonneg (h : Live L x z) : 0 ≤ z.r := by
  obtain ⟨P,u,m⟩ := h
  have g := hit_nonneg x m.hit
  rw [m.r] at g
  exact_mod_cast g

lemma mode_of_hit (c : Compat L) (f : Fits P L)
    (h : Hit p P x u) (b : mark u (Base.plane e) < ⊤) :
    ∃ z, Mode L x z P u :=
  ⟨⟨_, fun l => mark u (axis l.axis)⟩,c,f,h,(EReal.coe_toReal b.ne
    ((EReal.bot_lt_coe 0).trans_le (hit_nonneg x h)).ne').symm,fun _ _ => rfl⟩

lemma live_extend (h : Live L x z) (s : L ⊆ M) (c : Compat M) :
    ∃ w, w.r = z.r ∧ L.EqOn w.s z.s ∧ Live M x w := by
  obtain ⟨P,f⟩ := exists_fits c
  obtain ⟨u,m⟩ := mode_on h (fits_of_sub f s)
  exact ⟨⟨z.r, fun l => mark u (axis l.axis)⟩,rfl,fun _ hl => m.s _ hl,
    P,u,c,f,m.hit,m.r,fun _ _ => rfl⟩

lemma live_mul (h : Live L (x*y) z) :
    ∃ a b, Live L x a ∧ Live L y b ∧ Sums L z a b := by
  obtain ⟨P,u,m⟩ := h
  obtain ⟨w,hx,hy,k⟩ := Hit.of_mul m.hit
  have nx := hit_nonneg x hx
  have ny := hit_nonneg y hy
  have e' := mark.sum k ((EReal.bot_lt_coe 0).trans_le nx).ne'
    ((EReal.bot_lt_coe 0).trans_le ny).ne'
  rw [m.r] at e'
  have lt := e' ▸ EReal.coe_lt_top z.r
  obtain ⟨a,ma⟩ := mode_of_hit (x := x) m.compat m.fits hx
    ((le_add_of_nonneg_right ny).trans_lt lt)
  obtain ⟨b,mb⟩ := mode_of_hit (x := y) m.compat m.fits hy
    ((le_add_of_nonneg_left nx).trans_lt lt)
  refine ⟨a,b,⟨_,_,ma⟩,⟨_,_,mb⟩,?_,?_⟩
  · rw [ma.r,mb.r, ← EReal.coe_add] at e'
    exact_mod_cast e'
  · intro l hl i j hi hj
    rw [← m.s l hl, mark.sum k, ma.s l hl, mb.s l hl, hi,hj,EReal.coe_add]
    · simp [ma.s l hl,hi]
    · simp [mb.s l hl,hj]

variable {a b t δ : ℝ}

/-! Coercion equations to the raw prism. -/

lemma lo_pos (x : p.nonnegative e) (P) (ht : 0 < t) :
    (lo t x).val = p.proj P (.cut (Base.plane e) t) x := by
  rw [p.proj_cut_base P default]
  simp only [Spectra.lo, _root_.ite_eq_left ht]
  rfl

lemma lo_nonpos (x : p.nonnegative e) (ht : ¬ 0 < t) : lo t x = 0 := by
  simp [Spectra.lo,ht]

lemma upper_pos (x : p.nonnegative e) (P) (ht : 0 < t) :
    (upper t x).val = p.proj P (.cut (-Base.plane e) (-t)) x := by
  rw [upper_apply, AddSubgroupClass.coe_sub, lo_pos x P ht]
  exact sub_eq_iff_eq_add'.mpr (p.proj_cut_add _ _ _ ht.ne').symm

lemma listen_val (x : p.nonnegative e) (I : Band) (P) :
    (listen I x).val = p.proj P (I.cell e) x := by
  rw [listen_apply,AddSubgroupClass.coe_sub,lo_pos x P I.pos_b,lo_pos x P I.pos,p.proj_cell]

lemma up_val (x : p.nonnegative e) (a δ) (f : P l.axis = l.line) :
    (up l a δ x).val = p.proj P (.cut (-slope e l.axis a) (-δ)) x := by
  have e' : sheet l l.axis = P l.axis := f.symm
  exact p.proj_cut_eq (neg_slope_place (congrArg TLine.neg e') _ _)
    (by simpa using slope_place (congrArg TLine.pos e') e a) _ _

lemma down_val (x : p.nonnegative e) (a) (f : P l.axis = l.line) (h : δ ≠ 0) :
    (down l a δ x).val = p.proj P (.cut (slope e l.axis a) δ) x := by
  rw [down_apply,AddSubgroupClass.coe_sub,up_val x a δ f]
  exact sub_eq_iff_eq_add.mpr (p.proj_cut_add _ _ _ h).symm

lemma lo_lo (a b) (x : p.nonnegative e) : lo a (lo b x) = lo (min a b) x := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · apply Subtype.ext
      rw [lo_pos _ default ha,lo_pos _ default hb,lo_pos _ default (lt_min ha hb),p.proj_proj]
      congr 2
      ext
      rw [Cell.mem_inf,Cell.mem_cut ha.ne',Cell.mem_cut hb.ne',Cell.mem_cut (lt_min ha hb).ne',
        lt_min_iff]
    · rw [lo_nonpos _ hb,map_zero,lo_nonpos _ (by simp [hb])]
  · rw [lo_nonpos _ ha,lo_nonpos _ (by simp [ha])]

lemma lo_up (t l a δ) (x : p.nonnegative e) : lo t (up l a δ x) = up l a δ (lo t x) := by
  by_cases ht : 0 < t
  · have f := fits_sheet l l rfl
    apply Subtype.ext
    rw [lo_pos _ (sheet l) ht,up_val _ _ _ f,up_val _ _ _ f,lo_pos _ (sheet l) ht,
      p.proj_proj,p.proj_proj,inf_comm]
  · rw [lo_nonpos _ ht,lo_nonpos _ ht,map_zero]

lemma live_zero : ¬ Live L (0 : p.nonnegative e) z := by
  rintro ⟨_,_,m⟩
  exact m.hit.ne rfl

lemma live_lo (h : Live L (lo t x) z) : Live L x z ∧ z.r ≤ t := by
  by_cases ht : 0 < t
  · obtain ⟨P,u,m⟩ := h
    have b := m.hit
    rw [lo_pos _ P ht] at b
    exact ⟨m.replace b.of_proj, EReal.coe_le_coe_iff.mp (m.r ▸ b.of_cut ht.ne')⟩
  · rw [lo_nonpos _ ht] at h
    exact (live_zero h).elim

lemma live_upper (h : Live L (upper t x) z) : Live L x z ∧ t ≤ z.r := by
  by_cases ht : 0 < t
  · obtain ⟨P,u,m⟩ := h
    have b := m.hit
    rw [upper_pos _ P ht] at b
    exact ⟨m.replace b.of_proj, by simpa [m.r] using b.of_cut (neg_ne_zero.mpr ht.ne')⟩
  · rw [upper_apply,lo_nonpos _ ht, sub_zero] at h
    exact ⟨h,(not_lt.mp ht).trans (r_nonneg h)⟩

lemma lo_eq_zero (t) (x : p.nonnegative e) (h : ∀ z, ¬ Live ∅ x z) : lo t x = 0 := by
  by_cases ht : 0 < t
  · apply Subtype.ext
    rw [lo_pos _ default ht]
    by_contra nz
    obtain ⟨u,g,m⟩ := Hit.extract_single nz
    obtain ⟨z,b⟩ := mode_of_hit (x := x) compat_empty (by simp [Fits]) g
      ((mark.cut_bound ht.ne' m).trans_lt (EReal.coe_lt_top _))
    exact h z ⟨_,_,b⟩
  · exact lo_nonpos _ ht

lemma live_of_up (h : Live L (up l a δ x) z) (c : Compat (insert l L)) :
    Live L x z := by
  obtain ⟨P,f⟩ := exists_fits c
  obtain ⟨u,m⟩ := mode_on h (fits_of_sub f (Set.subset_insert _ _))
  have b := m.hit
  rw [up_val _ _ _ (f l (Set.mem_insert _ _))] at b
  exact m.replace b.of_proj

lemma live_up_bound (h : Live {l} (up l a δ x) z) (hp : 0 < δ) :
    ((a*z.r + δ : ℝ) : EReal) ≤ z.s l := by
  obtain ⟨P,u,m⟩ := h
  have b := m.hit
  rw [up_val _ _ _ (m.fits l rfl)] at b
  have g := b.of_cut (neg_ne_zero.mpr hp.ne')
  rw [mark.neg,m.slope_val (l := l) rfl,EReal.coe_neg,EReal.neg_le_neg_iff,EReal.le_sub_iff_add_le]
    at g
  · simpa only [add_comm (a*z.r) δ,EReal.coe_add] using g
  all_goals simp [-EReal.coe_mul]

lemma live_down_bound (h : Live {l} (down l a δ x) z) (hp : 0 < δ) :
    z.s l ≤ ((a*z.r + δ : ℝ) : EReal) := by
  obtain ⟨P,u,m⟩ := h
  have b := m.hit
  rw [down_val _ _ (m.fits l rfl) hp.ne'] at b
  have g := b.of_cut hp.ne'
  rw [m.slope_val (l := l) rfl,EReal.sub_le_iff_le_add] at g
  · simpa only [add_comm (a*z.r) δ,EReal.coe_add] using g
  all_goals simp [-EReal.coe_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Realize
