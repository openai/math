module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Space

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d}

/-!
# Marks and orders

On a possibly upgraded tape, lift marks to the same contact space.
Marks are vertical. Their availability is independent of representative.
-/

structure Layer (X : Space M D) where
  U : Tape M d
  extendsTape : X.T ⊆ U
  strong : D.Strong U

def Space.start (X : Space M D) : Layer X := ⟨_,Set.Subset.refl _, X.strong⟩

namespace Layer

variable {X : Space M D} {f : M.A}

instance : LE (Layer X) := ⟨fun Y Z => Y.U ⊆ Z.U⟩
instance : Preorder (Layer X) :=
  { le_refl := fun _ => Set.Subset.rfl
    le_trans := fun _ _ _ => Set.Subset.trans }

theorem start_le (Y : Layer X) : X.start ≤ Y := Y.extendsTape

theorem closed (Y : Layer X) : D.Closed Y.U := Y.strong.closed

/-- Order bound. For negative c read slope zero. -/
def V (Y : Layer X) (c : ℝ) (x : X.A) (a : ℝ) : Prop :=
  (∃ f, X.π f = x ∧ (f,mark ⟨c,a⟩) ∈ Y.U) ∧ (X.aug x ≠ 0 → a ≤ 0)

variable {Y Z : Layer X} {P : Page d} {x y : X.A}
variable {a b c h : ℝ} {R : Cell d}

theorem V.up (hx : Y.V c x a) (hz : Y ≤ Z) : Z.V c x a :=
  let ⟨_,e,h⟩ := hx.1; ⟨⟨_,e,hz h⟩,hx.2⟩

theorem V.mono (hx : Y.V c x a) (ha : b ≤ a) : Y.V c x b :=
  let ⟨_,e,h⟩ := hx.1
  ⟨⟨_, e, Y.closed.lower_mark h ha⟩, fun h => ha.trans (hx.2 h)⟩

theorem V.add (hx : Y.V c x a) (hy : Y.V c y a) : Y.V c (x+y) a := by
  obtain ⟨f,rfl,hf⟩ := hx.1
  obtain ⟨g,rfl,hg⟩ := hy.1
  refine ⟨⟨_,map_add ..,Y.closed.add hf hg⟩,?_⟩
  rw [map_add]
  by_cases h : X.aug (X.π f) = 0
  · rw [h,zero_add]; exact hy.2
  · exact fun _ => hx.2 h

theorem V.smul (hx : Y.V c x a) (q : ℚ) : Y.V c (q • x) a :=
  let ⟨f,e,h⟩ := hx.1
  ⟨⟨_, by simp [e], Y.closed.smul h q⟩, fun hs => hx.2 (fun h => hs (by simp [h]))⟩

theorem V.neg (hx : Y.V c x a) : Y.V c (-x) a := by
  simpa using hx.smul (-1)

theorem V.sub (hx : Y.V c x a) (hy : Y.V c y a) : Y.V c (x-y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem V.mul (hx : Y.V c x a) (hy : Y.V c y b) :
    Y.V c (x*y) (a+b) :=
  let ⟨_,e,h⟩ := hx.1
  let ⟨_,e',h'⟩ := hy.1
  ⟨⟨_, by simp [e,e'], Y.closed.mul_mark h h'⟩, fun hs =>
    add_nonpos (hx.2 (fun h => hs (by simp [h]))) (hy.2 (fun h => hs (by simp [h])))⟩

theorem v_bound {q : ℚ} (hq : q ≠ 0 → a ≤ 0) : Y.V c (algebraMap ℚ X.A q) a :=
  ⟨⟨_, AlgHom.commutes .., Y.closed.scalar
      (fun h δ _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) (hq h))⟩,
    fun h => hq (by simpa using h)⟩

theorem V.scalar (hx : Y.V c x a) : Y.V c (X.scalar x) a := v_bound hx.2

@[simp] theorem v_zero : Y.V c 0 a := by
  simpa using v_bound (Y := Y) (c := c) (a := a) (q := 0) (by simp)

theorem v_const (q : ℚ) : Y.V c (algebraMap ℚ X.A q) 0 := v_bound (fun _ => le_rfl)
theorem v_one : Y.V c 1 0 := by simpa using v_const (Y := Y) (c := c) 1

theorem v_π (hf : M.aug f = 0) (ht : (f,mark ⟨c,a⟩) ∈ Y.U) :
    Y.V c (X.π f) a := ⟨⟨_,rfl,ht⟩,by simp [hf]⟩

theorem V.pow (h : Y.V c x b) (n : ℕ) : Y.V c (x^n) (n*b) := by
  induction n with
  | zero => simp; exact v_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

variable {I : Type*} {s : Finset I} {v : I → X.A}

theorem v_sum (h : ∀ i ∈ s, Y.V c (v i) a) : Y.V c (∑ i ∈ s, v i) a :=
  Finset.sum_induction _ (fun x => Y.V c x a) (fun _ _ => V.add) v_zero h

theorem v_prod {r : I → ℝ} (h : ∀ i ∈ s, Y.V c (v i) (r i)) :
    Y.V c (∏ i ∈ s, v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction with
  | empty => simp; exact v_one
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem based (Y : Layer X) : Based Y.U := X.based.extend Y.extendsTape

theorem V.raw (h : Y.V c (X.π f) a) : (f,mark ⟨c,a⟩) ∈ Y.U := by
  obtain ⟨g,hg,hm⟩ := h.1
  obtain ⟨ha,h0⟩ := (X.ker (f-g)).mp (by simp [hg])
  have hi : (f-g,mark ⟨c,a⟩) ∈ Y.U :=
    Y.closed.compare Y.based ha (Y.extendsTape (h0 a)) (P := mainPage) (R := ∅)
      (by simp [Facets]) fun z hz => by
        simpa using (Form.mk c a).level_le (D.pos.trans hz.1).le
  simpa using Y.closed.add hi hm

theorem V.raw_rep (h : Y.V c x a) (hf : X.π f = x) :
    (f,mark ⟨c,a⟩) ∈ Y.U := by subst x; exact h.raw

theorem V.proj_pos (h : Y.V c x a) (ha : X.aug x = 0) (C : Cut d) :
    Y.V c (X.proj P C x) a := by
  obtain ⟨f,hf,ht⟩ := (Space.conf_proj (P := P) (C := C) (x := x)).1
  obtain ⟨g,hg,hs⟩ := (Space.conf_rest (P := P) (C := C) (x := x)).1
  have hp := Space.rep_pos hf (Space.proj_pos ha)
  rw [←hf]
  exact v_π hp (Y.closed.transfer Y.based hp
    (Space.rep_pos hg (by simp [ha,Space.proj_pos ha]))
    (h.raw_rep (by simp [hf,hg]))
    (Y.extendsTape ht) (Y.extendsTape hs))

theorem V.proj (h : Y.V c x a) (P : Page d) (C : Cut d) :
    Y.V c (X.proj P C x) a := by
  have hd := (h.sub h.scalar).proj_pos (P := P) (by simp) C
  rw [map_sub, Space.proj_scalar] at hd
  split at hd
  · simpa using hd.add h.scalar
  · simpa using hd

theorem V.part (h : Y.V c x a) (P : Page d) (R : Cell d) :
    Y.V c (X.part P R x) a := by
  induction R using Finset.induction with
  | empty => simpa
  | insert _ _ hc ih => rw [Space.part_insert hc]; exact ih.proj ..

variable {c' : ℝ}

theorem V.compare_pos (h : Y.V c x a) (ha : X.aug x = 0) (hr : X.In P x R)
    (hc : ∀ z ∈ region D.a R, -(max c' 0) * z.1 + b ≤ -(max c 0) * z.1 + a) :
    Y.V c' x b := by
  obtain ⟨f,rfl,ht⟩ := hr.merge ha
  rw [Space.aug_π] at ha
  exact v_π ha (Y.closed.compare Y.based ha h.raw (ht.extend Y.extendsTape) hc)

theorem V.compare (h : Y.V c x a) (hr : X.In P x R)
    (hb : X.aug x ≠ 0 → b ≤ 0)
    (hc : ∀ z ∈ region D.a R, -(max c' 0) * z.1 + b ≤ -(max c 0) * z.1 + a) :
    Y.V c' x b := by
  have hd := (h.sub h.scalar).compare_pos (by simp) (hr.sub hr.scalar) hc
  rw [← sub_add_cancel x (X.scalar x)]
  exact hd.add (v_bound hb)

theorem V.aug (h : Y.V c x a) : X.aug x ≠ 0 → a ≤ 0 := h.2

theorem V.slope (h : Y.V c x a) (hc : c ≤ c') : Y.V c' x a :=
  h.compare (P := mainPage) Space.in_empty h.aug fun z hz => by
    have := D.pos.trans hz.1
    gcongr

theorem V.gain (h : Y.V c x a) (ha : X.aug x = 0) (hc : 0 ≤ c) (h' : c ≤ c') :
    Y.V c' x (a+(c'-c)*D.a) :=
  h.compare_pos ha (P := mainPage) Space.in_empty fun z hz => by
    rw [max_eq_left hc,max_eq_left (hc.trans h')]
    nlinarith [hz.1]

theorem v_low (Y : Layer X) (c : ℝ) (x : X.A) : ∃ a, Y.V c x a := by
  obtain ⟨f,rfl⟩ := X.surj x
  obtain ⟨a,h⟩ := Y.based f
  have hx : Y.V 0 (X.π f) (min a 0) :=
    ⟨⟨_,rfl,Y.closed.lower_base h (min_le_left ..)⟩,fun _ => min_le_right ..⟩
  exact ⟨_, hx.compare (P := mainPage) Space.in_empty hx.2 fun z hz => by
    have := D.pos.trans hz.1
    simp [mul_nonneg (le_max_right c 0) this.le]⟩

theorem v_root {n : ℕ} (hn : 0 < n) (hp : Y.V c (x^n) (n*a)) : Y.V c x a :=
  let ⟨_,⟨f,hf,h⟩,_⟩ := Y.v_low c x
  ⟨⟨_,hf,Y.closed.root hn h (hp.raw_rep (by simp [hf]))⟩, fun ha =>
    nonpos_of_mul_nonpos_right (hp.2 (by simp [ha])) (by positivity)⟩

theorem v_height_pos (ha : X.aug x = 0) (h : ∀ b < a, Y.V c x b) : Y.V c x a := by
  obtain ⟨f,rfl⟩ := X.surj x
  rw [Space.aug_π] at ha
  exact v_π ha (Y.strong.height Y.based ha fun _ hb => (h _ hb).raw)

theorem v_height (h : ∀ b < a, Y.V c x b) : Y.V c x a := by
  rw [← sub_add_cancel x (X.scalar x)]
  exact V.add (v_height_pos (by simp) fun _ hb => (h _ hb).sub (h _ hb).scalar)
    (v_bound fun ha => le_of_forall_lt_imp_le_of_dense fun _ hb => (h _ hb).2 ha)

theorem v_operator {g : I → M.A} {coeff : I → Op}
    (hf : M.aug f = 0)
    (he : M.ι f = ∑ i ∈ s, M.ι (g i) * .single 0 (coeff i))
    (hg : ∀ i ∈ s, Y.V 0 (X.π (g i)) a) : Y.V 0 (X.π f) a :=
  v_π hf (Y.closed.operator he fun i hi => (hg i hi).raw)

end Layer

/-! ## Promotion along an arena embedding -/

open Cardinal

def Room (M : Arena Op) (d : Type) [Fintype d] : Prop :=
  #(Request M d) ≤ #M.Row

variable {N : Arena Op} {X : Space M D}

structure Promotion (Y : Layer X) (L : Lift M N) (Z : Space N D) : Prop where
  incl : L.taps '' Y.U ⊆ Z.T
  good : ∀ ⦃O g⦄, D.Good Y.U O g → D.Good Z.T (O.image L.taps) g

theorem promote (Y : Layer X) (L : Lift M N) (hs : #(↥(Set.range L.y)ᶜ) = #N.Row)
    (hr : Room N d) :
    ∃ Z, Promotion Y L Z := by
  let G (O : Book N d) (g) := ∃ S, D.Good Y.U S g ∧ O = S.image L.taps
  have hf (f : M.A) (t : Tag d) : L.taps (f,t) ∈ active (Set.range L.y) :=
    fun _ hx => L.fresh hx _
  have hs₀ : D.Stage (L.taps '' Y.U) G (Set.range L.y) := by
    constructor
    · rintro _ _ ⟨_,hg,rfl⟩
      exact hg.push L
    · rintro _ _ ⟨_,_,rfl⟩ _ ht
      obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ht
      exact hf _ _
    · rintro _ ⟨_,_,rfl⟩
      exact hf _ _
    · rintro _ ⟨x,rfl⟩
      obtain ⟨a,ha⟩ := Y.based (M.X x)
      exact ⟨a,_,ha,by simp [Lift.taps]⟩
  obtain ⟨_,h1,h2,h3⟩ := hs₀.saturate hs hr
  obtain ⟨_,h4,h5⟩ := h3.space
  exact ⟨_,h1.trans h4,fun _ _ hg => h5 (h2 ⟨_,hg,rfl⟩)⟩

namespace Promotion

variable {Y : Layer X} {L : Lift M N} {Z : Space N D} (p : Promotion Y L Z)
include p

lemma tap {f t} (ht : (f,t) ∈ Y.U) : (L.push f,t) ∈ Z.T :=
  p.incl ⟨_,ht,rfl⟩

def map (p : Promotion Y L Z) : X.A →ₐ[ℚ] Z.A :=
  X.π.liftOfSurjective X.surj (Z.π.comp L.push) fun f hf =>
    let ⟨ha,h⟩ := (X.ker f).mp hf
    (Z.ker _).mpr ⟨by simpa,fun _ => p.tap (Y.start_le (h _))⟩

@[simp] lemma map_π (f) : p.map (X.π f) = Z.π (L.push f) :=
  AlgHom.liftOfSurjective_apply ..

@[simp] lemma aug (x) : Z.aug (p.map x) = X.aug x := by
  obtain ⟨_,rfl⟩ := X.surj x
  simp

variable {x : X.A} {P : Page d}

lemma v {a c} (hv : Y.V c x a) : Z.start.V c (p.map x) a :=
  let ⟨f,hf,h⟩ := hv.1
  ⟨⟨_,by rw [←hf,p.map_π],p.tap h⟩,by simpa using hv.2⟩

lemma conf {C} (hx : X.Conf P x C) : Z.Conf P (p.map x) C :=
  let ⟨_,hf,h⟩ := hx.1
  ⟨⟨_,by rw [←hf,p.map_π],p.tap (Y.extendsTape h)⟩,by simpa using hx.2⟩

@[simp] lemma map_proj (C) : p.map (X.proj P C x) = Z.proj P C (p.map x) := by
  symm
  apply Space.Piece.proj
  exact ⟨p.conf Space.conf_proj,
    by rw [← map_sub]; exact p.conf Space.conf_rest,
    fun h => by simp [Space.aug_proj,h]⟩

@[simp] lemma map_part (R) : p.map (X.part P R x) = Z.part P R (p.map x) := by
  induction R using Finset.induction with
  | empty => simp
  | insert _ _ h ih => rw [Space.part_insert h,p.map_proj,ih,Space.part_insert h]

end Promotion
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
