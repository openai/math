module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationFrame

/-!
## Extension of sensors from one frame to another

Along a fit, there is a cylinder operation. Along an enlargement
we also intersect with reference cylinders on all extra blocks.
This preserves meets and normalized volume, and composes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped Classical

namespace BSD.P2.SensorAtlas
open SharedCat Colors

variable {A : SensorAtlas} {F E K : A.Frame}

def token (b : A.Block) : (A.block b).L := (A.spec b.1).2.eye.val

theorem sensor_token (b : A.Block) : (A.block b).Sensor (token b) :=
  (A.spec b.1).2.eye.sensor

theorem empty_size (A : SensorAtlas) : size (⊤ : A.empty.L) = 1 := by
  change size (⊤ : A.L (ι := Empty) A.empty.pole) = _
  rw [A.size_top]; simp

namespace Frame

namespace Fits

def cyl (h : F.Fits E) : F.L → E.L := A.J.W.cyl h.emb E.pole h.le

theorem cyl_as (h : F.Fits E) (f : F.I ↪ E.I)
    (hf : ∀ i, E.pos (f i) = F.pos i) (le : F.pole ≤ fun i => E.pole (f i)) :
    h.cyl = A.J.W.cyl f E.pole le := by
  obtain rfl := h.unique hf
  rfl

theorem cyl_mono (h : F.Fits E) : Monotone h.cyl := A.J.W.cyl_mono _ _

theorem cyl_inf (h : F.Fits E) (x y) :
    h.cyl (x ⊓ y) = h.cyl x ⊓ h.cyl y := A.J.W.cyl_inf _ _ _ _

theorem cyl_sensor (h : F.Fits E) {x} (hx : F.Sensor x) : E.Sensor (h.cyl x) :=
  Wire.cyl_sensor _ _ A.J.standard.hasLengths A.J.restricts hx

theorem cyl_refl (h : F.Fits F) (x) : h.cyl x = x := by
  rw [h.cyl_as (.refl _) (fun _ => rfl) le_rfl, Wire.cyl_refl,
    Sheet.incl_refl, Subobject.push_id]

theorem cyl_trans (h : F.Fits E) (k : E.Fits K) {x y} (hy : y ≤ h.cyl x) :
    k.cyl y ≤ (h.trans k).cyl x := by
  refine (k.cyl_mono hy).trans ?_
  rw [(h.trans k).cyl_as (h.emb.trans k.emb) (fun i => (k.pos _).trans (h.pos i))
    (fun i => (h.le i).trans (k.le _)), cyl, cyl, Wire.cyl_cyl]
  exact inf_le_right

theorem cyl_hit (h : F.Fits E) (i) : (E.pos (h.emb i)).1 ∈ F.X := by
  rw [h.pos]
  exact F.plan.hit i

/-- Independence for a partition into blocks/groups of blocks. -/
theorem size_iInf_cyl {ι : Type} [Fintype ι] (P : ι → A.Frame)
    (h : ∀ i, (P i).Fits E)
    (part : ∀ b ∈ E.X, ∃! i, b ∈ (P i).X)
    (x : ∀ i, (P i).L) :
    size (⨅ i, (h i).cyl (x i)) = ∏ i, size (x i) := by
  refine A.J.W.size_iInf_cyl (fun i => (h i).emb) ?_ E.pole (fun i => (h i).le) x
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ e
    change (h i).emb k = (h j).emb l at e
    have ij := (part _ (E.plan.hit _)).unique ((h i).cyl_hit k)
      (y₂ := j) (by rw [e]; exact (h j).cyl_hit _)
    cases ij
    cases (h i).emb.injective e
    rfl
  · intro j
    obtain ⟨i,hi,-⟩ := part _ (E.plan.hit j)
    obtain ⟨k,rfl⟩ := (h i).covers hi
    exact ⟨⟨i,k⟩,rfl⟩

end Fits

theorem extraFit (h : F ≤ E) (b : ↥(E.X \ F.X)) : (A.block b.val).Fits E :=
  h.extra (Finset.mem_sdiff.mp b.property).1 (Finset.mem_sdiff.mp b.property).2

/-- Extension by adjoining the extra blocks with their type sensors. -/
def widen (h : F ≤ E) (x : F.L) : E.L :=
  h.fits.cyl x ⊓ ⨅ b, (extraFit h b).cyl (token b.val)

theorem widen_le (h : F ≤ E) (x) : widen h x ≤ h.fits.cyl x := inf_le_left

theorem widen_le_extra (h : F ≤ E) (x) {b} (hb : b ∈ E.X) (hn : b ∉ F.X) :
    widen h x ≤ (h.extra hb hn).cyl (token b) :=
  inf_le_of_right_le (iInf_le (fun b => (extraFit h b).cyl (token b.val)) ⟨b,Finset.mem_sdiff.mpr ⟨hb,hn⟩⟩)

theorem le_widen (h : F ≤ E) {x y} (h₁ : y ≤ h.fits.cyl x)
    (h₂ : ∀ b (hb : b ∈ E.X) (hn : b ∉ F.X), y ≤ (h.extra hb hn).cyl (token b)) :
    y ≤ widen h x :=
  le_inf h₁ (le_iInf fun b => h₂ _ (Finset.mem_sdiff.mp b.property).1 (Finset.mem_sdiff.mp b.property).2)

theorem widen_sensor (h : F ≤ E) {x} (hx : F.Sensor x) : E.Sensor (widen h x) :=
  (h.fits.cyl_sensor hx).inf (IsSensor.iInf fun b => (extraFit h b).cyl_sensor (sensor_token _))

theorem widen_inf (h : F ≤ E) (x y) :
    widen h (x ⊓ y) = widen h x ⊓ widen h y := by
  simp only [widen,Fits.cyl_inf]
  symm
  rw [inf_inf_inf_comm,inf_idem]

theorem widen_bot (h : F ≤ E) : widen h ⊥ = ⊥ := by
  rw [widen,Fits.cyl,Wire.cyl_bot,bot_inf_eq]

theorem widen_same (h : F ≤ E) (he : F.X = E.X) (x) : widen h x = h.fits.cyl x :=
  le_antisymm (widen_le ..) (le_widen h le_rfl fun _ hb hn => (hn (he.symm ▸ hb)).elim)

theorem widen_refl (x : F.L) : widen le_rfl x = x :=
  (widen_same _ rfl x).trans (Fits.cyl_refl ..)

structure Piece (E : A.Frame) where
  frame : A.Frame
  fit : frame.Fits E
  val : frame.L

def pieces (h : F ≤ E) (x : F.L) : Option ↥(E.X \ F.X) → Piece E
  | none => ⟨F,h.fits,x⟩
  | some b =>
    ⟨_,h.extra (Finset.mem_sdiff.mp b.property).1 (Finset.mem_sdiff.mp b.property).2,
      token b.val⟩

theorem pieces_partition (h : F ≤ E) (x : F.L) (b) (hb : b ∈ E.X) :
    ∃! i, b ∈ (pieces h x i).frame.X := by
  by_cases hF : b ∈ F.X
  · refine ⟨none,hF, ?_⟩
    rintro (_|c) hc
    · rfl
    · cases (show b = c.val from Finset.mem_singleton.mp hc)
      exact ((Finset.mem_sdiff.mp c.property).2 hF).elim
  · refine ⟨some ⟨b,Finset.mem_sdiff.mpr ⟨hb,hF⟩⟩,Finset.mem_singleton_self _, ?_⟩
    rintro (_|c) hc
    · exact (hF hc).elim
    · exact congrArg some (Subtype.ext (show b = c.val from Finset.mem_singleton.mp hc).symm)

theorem size_widen (h : F ≤ E) (x) :
    size (widen h x) = size x * A.mass (E.X \ F.X) := by
  let p := pieces h x
  have eq : widen h x = ⨅ i, (p i).fit.cyl (p i).val := by
    apply le_antisymm
    · apply le_iInf
      rintro (_|c)
      · exact widen_le h x
      · exact widen_le_extra h x (Finset.mem_sdiff.mp c.property).1 (Finset.mem_sdiff.mp c.property).2
    · exact le_widen h (iInf_le (fun i => (p i).fit.cyl (p i).val) none) (fun b hb hn =>
        iInf_le (fun i => (p i).fit.cyl (p i).val) (some ⟨b,Finset.mem_sdiff.mpr ⟨hb,hn⟩⟩))
  rw [eq, Fits.size_iInf_cyl (fun i => (p i).frame) (fun i => (p i).fit) (pieces_partition h x) (fun i => (p i).val), Fintype.prod_option]
  exact congrArg (size x * ·) ((E.X \ F.X).prod_attach (fun b => A.weight b.1))

theorem widen_le_widen (h : F ≤ E) (x y) :
    widen h x ≤ widen h y ↔ x ≤ y := by
  refine ⟨fun hy => inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left ?_),
    fun h' => Monotone.of_map_inf (widen_inf h) h'⟩
  apply mul_right_cancel₀ (A.mass_pos (E.X \ F.X)).ne'
  rw [← size_widen h,← size_widen h,widen_inf, inf_eq_left.mpr hy]

def vol (F : A.Frame) (x : F.L) := size x / A.mass F.X

theorem vol_widen (h : F ≤ E) (x) : E.vol (widen h x) = F.vol x := by
  rw [vol, vol, size_widen, ← A.mass_sdiff h.fits.subset, mul_comm (size x)]
  exact mul_div_mul_left _ _ (A.mass_pos _).ne'

theorem eq_of_vol (F : A.Frame) {x y} (hle : x ≤ y) (hv : F.vol x = F.vol y) :
    x = y :=
  eq_of_le_of_size_eq hle (div_left_inj' (A.mass_pos _).ne' |>.mp hv)

theorem widen_trans (h : F ≤ E) (k : E ≤ K) (x) :
    widen k (widen h x) = widen (h.trans k) x := by
  refine eq_of_vol K (le_widen _ ?_ ?_) (by rw [vol_widen,vol_widen,vol_widen])
  · exact (widen_le ..).trans (h.fits.cyl_trans k.fits (widen_le h x))
  intro b hb hn
  by_cases he : b ∈ E.X
  · exact (widen_le ..).trans ((h.extra he hn).cyl_trans k.fits
      (widen_le_extra h x he hn))
  · exact widen_le_extra k _ hb he

def root (h : A.empty ≤ F) : F.L := widen h ⊤

theorem root_sensor (h : A.empty ≤ F) : F.Sensor (root h) :=
  widen_sensor h (IsSensor.top _)

theorem size_root (h : A.empty ≤ F) : size (root h) = A.mass F.X := by
  rw [root,size_widen,empty_size,one_mul,show A.empty.X = ∅ from rfl,Finset.sdiff_empty]

theorem positive (h : A.empty ≤ F) : 0 < size (⊤ : F.L) :=
  lt_of_lt_of_le (by rw [size_root h]; exact A.mass_pos _)
    (size_strictMono.monotone (show root h ≤ ⊤ from le_top))

theorem root_block (b : A.Block) : root (empty_le_block b) = token b := by
  have hb : b ∈ (A.block b).X := Finset.mem_singleton_self _
  have le := widen_le_extra (empty_le_block b) ⊤ hb (Finset.notMem_empty _)
  rw [Fits.cyl_refl] at le
  refine eq_of_le_of_size_eq le ?_
  rw [size_root]
  exact A.mass_singleton b

end Frame

/-! Pairing. -/

section

variable {ι κ : Type}

def Plan.pair (m : A.Plan ι) (n : A.Plan κ) (d : Disjoint m.X n.X) : A.Plan (ι ⊕ κ) where
  X := m.X ∪ n.X
  pos := ⟨Sum.elim m.pos n.pos, Sum.elim_injective.mpr
    ⟨m.pos.injective,n.pos.injective,
      fun i j e => Finset.disjoint_left.mp d (m.hit i) (by rw [e]; exact n.hit j)⟩⟩
  range := by
    ext x
    rw [mem_axes,Finset.mem_union]
    constructor
    · rintro ⟨(i|j),rfl⟩
      · exact Or.inl (m.hit i)
      · exact Or.inr (n.hit j)
    · rintro (h|h)
      · obtain ⟨i,e⟩ := m.covers h
        exact ⟨Sum.inl i,e⟩
      · obtain ⟨j,e⟩ := n.covers h
        exact ⟨Sum.inr j,e⟩

variable (A) [Finite ι] [Finite κ] (D : ι → Pole) (D' : κ → Pole)

def left : A.L D → A.L (Sum.elim D D') :=
  A.J.W.cyl .inl _ le_rfl

def right : A.L D' → A.L (Sum.elim D D') :=
  A.J.W.cyl .inr _ le_rfl

theorem left_sensor {x} (hx : A.Sensor D x) : A.Sensor _ (A.left D D' x) :=
  Wire.cyl_sensor _ _ A.J.standard.hasLengths A.J.restricts hx

theorem right_sensor {x} (hx : A.Sensor D' x) : A.Sensor _ (A.right D D' x) :=
  Wire.cyl_sensor _ _ A.J.standard.hasLengths A.J.restricts hx

theorem left_inf (x y) :
    A.left D D' (x ⊓ y) = A.left D D' x ⊓ A.left D D' y :=
  A.J.W.cyl_inf _ _ _ _

theorem left_top : A.left D D' ⊤ = ⊤ :=
  A.J.W.cyl_full_top .inl _

theorem left_mono : Monotone (A.left D D') :=
  Monotone.of_map_inf (A.left_inf D D')

theorem left_level (e) (t) :
    A.left D D' ((Term.eval e (A.readings D)).level t) =
      ((e.rename (Prod.map Sum.inl id)).eval (A.readings (Sum.elim D D'))).level t :=
  A.J.W.cyl_eval_level .inl _ _ rfl _ _

theorem right_inf (x y) :
    A.right D D' (x ⊓ y) = A.right D D' x ⊓ A.right D D' y :=
  A.J.W.cyl_inf _ _ _ _

theorem right_top : A.right D D' ⊤ = ⊤ :=
  A.J.W.cyl_full_top .inr _

theorem right_mono : Monotone (A.right D D') :=
  Monotone.of_map_inf (A.right_inf D D')

theorem right_level (e) (t) :
    A.right D D' ((Term.eval e (A.readings D')).level t) =
      ((e.rename (Prod.map Sum.inr id)).eval (A.readings (Sum.elim D D'))).level t :=
  A.J.W.cyl_eval_level .inr _ _ rfl _ _

theorem size_pair (x y) :
    size (A.left D D' x ⊓ A.right D D' y) = size x * size y :=
  A.J.W.size_inf_cyl .inl .inr (by
    change Function.Bijective (Sum.elim Sum.inl Sum.inr : ι ⊕ κ → _)
    simp [Function.bijective_id]) _ _ _ _ _

theorem size_left (x) :
    size (A.left D D' x) = size x * size (⊤ : A.L D') := by
  rw [← A.size_pair,A.right_top,inf_top_eq]

theorem size_right (y) :
    size (A.right D D' y) = size (⊤ : A.L D) * size y := by
  rw [← A.size_pair,A.left_top,top_inf_eq]

end

namespace Frame

abbrev pair (F E : A.Frame) (d : Disjoint F.X E.X) : A.Frame :=
  (F.plan.pair E.plan d).frame (Sum.elim F.pole E.pole)

theorem size_join (p : F.Fits K) (q : E.Fits K)
    (extra : K.X \ F.X = E.X) (x y) :
    size (p.cyl x ⊓ q.cyl y) = size x * size y := by
  refine A.J.W.size_inf_cyl p.emb q.emb ?_ _ _ _ _ _
  constructor
  · refine Sum.elim_injective.mpr ⟨p.emb.injective,q.emb.injective,?_⟩
    intro i j h
    have a := q.cyl_hit j
    rw [← h, ← extra] at a
    exact (Finset.mem_sdiff.mp a).2 (p.cyl_hit i)
  intro k
  by_cases h : (K.pos k).1 ∈ F.X
  · obtain ⟨i,rfl⟩ := p.covers h
    exact ⟨Sum.inl i,rfl⟩
  · have g : (K.pos k).1 ∈ E.X := by
      rw [← extra]
      exact Finset.mem_sdiff.mpr ⟨K.plan.hit k,h⟩
    obtain ⟨j,rfl⟩ := q.covers g
    exact ⟨Sum.inr j,rfl⟩

theorem fits_join (p : F.Fits K) (q : E.Fits K) (r : A.empty ≤ E)
    (extra : K.X \ F.X = E.X) : F ≤ K := by
  refine ⟨p, fun {b} hb hn => ?_⟩
  have h : b ∈ E.X := by rw [← extra]; exact Finset.mem_sdiff.mpr ⟨hb,hn⟩
  exact (empty_le_iff.mp r _ h).trans q

theorem widen_join (p : F.Fits K) (q : E.Fits K) (r : A.empty ≤ E)
    (extra : K.X \ F.X = E.X) (x) :
    widen (fits_join p q r extra) x = p.cyl x ⊓ q.cyl (root r) := by
  symm
  apply eq_of_le_of_size_eq
  · refine le_widen _ inf_le_left ?_
    intro b hb hn
    have h : b ∈ E.X := by rw [← extra]; exact Finset.mem_sdiff.mpr ⟨hb,hn⟩
    exact inf_le_of_right_le ((empty_le_iff.mp r _ h).cyl_trans q
      (widen_le_extra r ⊤ h (Finset.notMem_empty _)))
  · rw [size_join p q extra,size_root,size_widen,extra]

variable (d : Disjoint F.X E.X)

theorem pair_fits_left : F.Fits (F.pair E d) := ⟨.inl, fun _ => rfl, le_rfl⟩

theorem pair_fits_right : E.Fits (F.pair E d) := ⟨.inr, fun _ => rfl, le_rfl⟩

theorem pair_cyl_left : (pair_fits_left d).cyl = A.left F.pole E.pole :=
  (pair_fits_left d).cyl_as .inl (fun _ => rfl) le_rfl

theorem pair_cyl_right : (pair_fits_right d).cyl = A.right F.pole E.pole :=
  (pair_fits_right d).cyl_as .inr (fun _ => rfl) le_rfl

end Frame
end BSD.P2.SensorAtlas

end OAI.NumberTheory.BirchSwinnertonDyer
