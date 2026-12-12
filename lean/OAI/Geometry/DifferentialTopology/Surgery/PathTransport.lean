import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Order.Filter.Germ.Basic
import OAI.Geometry.DifferentialTopology.Surgery.Cospans

/-!
Group-valued transport on paths respects concatenation and homotopy. Conjugation compares loops
based at different points.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {A B X Y : Type}
 [TopologicalSpace A]
 [TopologicalSpace B]
 [TopologicalSpace X]
 [TopologicalSpace Y]

structure ContinuousInto (f : A → X) (U : Set X) : Prop where
  continuous : Continuous f
  mem : ∀ t, f t ∈ U

variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

variable {R S : Set X} {p q : Time → X} {T : Set Y}

lemma ContinuousInto.comp_left {f : A → X} (a : ContinuousInto f U)
   {s : B → A} (c : Continuous s) : ContinuousInto (f ∘ s) U :=
   ⟨a.continuous.comp c, fun _ => a.mem _⟩

lemma ContinuousInto.mono {f : A → X} (a : ContinuousInto f R) (s : R ⊆ S) : ContinuousInto f S :=
   ⟨a.continuous, fun x => s (a.mem x)⟩

lemma ContinuousInto.comp_right {f : A → X} (a : ContinuousInto f U) {g : X → Y}
   (s : ContinuousOn g U) (m : MapsTo g U T) : ContinuousInto (g ∘ f) T :=
   ⟨s.comp_continuous a.continuous a.mem, fun x => m (a.mem x)⟩

lemma ContinuousInto.const {x} (w : x ∈ U) : ContinuousInto (fun _ : A => x) U :=
  ⟨continuous_const, fun _ => w⟩

def toPath (a : ContinuousInto p U) : Path (p 0) (p 1) :=
   ⟨⟨p, a.continuous⟩, rfl, rfl⟩

def loopJoin (p q : Time → X) (t : Time) :=
 if e : t.val ≤ 1/2 then p ⟨2*t.val, by obtain ⟨m, n⟩ := t.prop; constructor <;> simp at * <;> linarith⟩
 else q ⟨2*t.val-1, by obtain ⟨m, n⟩ := t.prop;constructor <;> simp at * <;> linarith⟩
infixr:80 " |>+ " => loopJoin

omit [TopologicalSpace X] in
@[simp] lemma loopJoin_zero (p q : Time → X) : (p |>+ q) 0 = p 0 := by simp [loopJoin]

omit [TopologicalSpace X] in
@[simp] lemma loopJoin_one (p q : Time → X) : (p |>+ q) 1 = q 1 := by
 unfold loopJoin;rw [dite_eq_right (by norm_num)]
 congr
 norm_num

lemma ContinuousInto.concat (a : ContinuousInto p U) (b : ContinuousInto q U) (e : p 1 = q 0) :
   ContinuousInto (p |>+ q) U := by
 refine ⟨?_,by intro t; unfold loopJoin; split <;> first | exact a.mem _ | exact b.mem _⟩
 convert! ((toPath a).trans ((toPath b).cast e rfl)).continuous
 ext
 rw [Path.trans_apply]
 rfl

def subinterval (a b t : Time) : Time :=
 ⟨(1-t.val)*a.val + t.val*b.val,
   (convex_Icc _ _ (𝕜 := ℝ) a.prop b.prop
    (a := 1-t.val) (b := t.val)
    (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring))⟩

@[simp] lemma subinterval_l (a b) : subinterval a b 0 = a := by simp [subinterval]

@[simp] lemma subinterval_r (a b) : subinterval a b 1 = b := by simp [subinterval]

@[simp] lemma subinterval_self (a t) : subinterval a a t = a :=
 Subtype.ext (by simp [subinterval];ring)

@[simp] lemma subinterval_unit (t : Time) : subinterval 0 1 t = t := by simp [subinterval]

@[simp] lemma subinterval_rev (t : Time) : subinterval 1 0 t = unitInterval.symm t := by
  simp [subinterval];rfl

@[fun_prop] lemma continuous_subinterval {a b t : X → Time} (x : Continuous a) (y : Continuous b)
    (z : Continuous t) : Continuous (fun u => subinterval (a u) (b u) (t u)) := by
 unfold subinterval;fun_prop

structure PathCharacter (U : Set X) (H : (Time → X) → G) : Prop where
 const : ∀ x ∈ U, H (fun _ => x) = 1
 square : ∀ {p : Time × Time → X}, ContinuousInto p U →
    H (fun t => p (t, 0)) * H (fun t => p (1, t)) =
    H (fun t => p (0, t)) * H (fun t => p (t, 1))

lemma PathCharacter.subinterval_concat (h : PathCharacter U H) (v : ContinuousInto p U)
    (a b c : Time) :
 H (p ∘ subinterval a b) * H (p ∘ subinterval b c) = H (p ∘ subinterval a c) := by
 have w := h.square (v.comp_left
    (s := fun z : Time × Time => subinterval (subinterval a b z.1) (subinterval a c z.1) z.2)
    (by fun_prop))
 simpa only [comp_apply, subinterval_l, subinterval_r, subinterval_self, h.const _ (v.mem a),
     one_mul] using! w

lemma PathCharacter.map_reverse (h : PathCharacter U H) (a : ContinuousInto p U) :
    H (p ∘ unitInterval.symm) = (H p)⁻¹ := by
  have w := h.subinterval_concat a 0 1 0
  apply eq_inv_of_mul_eq_one_right
  simpa only [comp_def, subinterval_unit, subinterval_rev, subinterval_self,
      h.const _ (a.mem 0)] using w

lemma PathCharacter.map_concat (h : PathCharacter U H) (a : ContinuousInto p U)
    (b : ContinuousInto q U)
   (e : p 1 = q 0) :
 H (p |>+ q) = H p * H q := by
 let d : Time := ⟨1/2, by norm_num⟩
 have w := h.subinterval_concat (a.concat b e) 0 d 1
 simp only [comp_def, subinterval_unit] at w
 conv_lhs => rw [← w]
 congr 1 <;> congr 1
 · funext x
   rw [loopJoin, dite_eq_left (by simp [subinterval, d];linarith [x.prop.2])]
   exact congr_arg p (Subtype.ext (by simp [subinterval, d];ring))
 · funext x
   rw [loopJoin]
   split
   · rename_i m
     simp [subinterval, d] at m
     have : x = 0 := Subtype.ext (by show x.val = 0;linarith [x.prop.1])
     subst x
     rw [←e]
     exact congr_arg p (Subtype.ext (by simp [d]))
   exact congr_arg q (Subtype.ext (by simp [subinterval, d];ring))

lemma PathCharacter.mono (h : PathCharacter U H) (s : R ⊆ U) : PathCharacter R H :=
  ⟨fun _ t => h.const _ (s t), fun w => h.square (w.mono s)⟩

lemma PathCharacter.pullback
   {h : (Time → Y) → G} (a : PathCharacter T h)
   {f : X → Y} (u : ContinuousOn f U) (v : MapsTo f U T) :
   PathCharacter U (fun p => h (f ∘ p)) :=
  ⟨fun _ w => a.const _ (v w), fun w => a.square (w.comp_right u v)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Values of transport along paths between two fixed endpoints. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

def transportValues (U : Set X) (H : (Time→X)→G) (x y : X) : Set G :=
   {a| ∃p:Time→X,ContinuousInto p U ∧ p 0=x ∧ p 1=y ∧ H p=a}

variable {x y z : X} {a b c : G}

lemma PathCharacter.one_mem (h : PathCharacter U H) (q : x ∈ U) : 1 ∈ transportValues U H x x :=
    ⟨_, .const q, rfl, rfl, h.const x q⟩

omit [Group G] in
lemma ContinuousInto.mem_transportSet {p : Time→X} (i : ContinuousInto p U) :
    H p ∈ transportValues U H (p 0) (p 1) :=
   ⟨_, i, rfl, rfl, rfl⟩

lemma PathCharacter.chain (h : PathCharacter U H)
   (i : a ∈ transportValues U H x y) (j : b ∈ transportValues U H y z) :
   a*b ∈ transportValues U H x z := by
   obtain ⟨_, p, rfl, rfl, rfl⟩ := i
   obtain ⟨_, q, u, rfl, rfl⟩ := j
   exact ⟨_, p.concat q u.symm, loopJoin_zero .., loopJoin_one .., h.map_concat p q u.symm⟩

lemma PathCharacter.inv_mem (h : PathCharacter U H) (i : a ∈ transportValues U H x y) :
   a⁻¹ ∈ transportValues U H y x := by
   obtain ⟨_, p, rfl, rfl, rfl⟩ := i
   exact ⟨_, p.comp_left unitInterval.continuous_symm, by simp, by simp, h.map_reverse p⟩

omit [Group G] in lemma transportValues_pullback_subset {V:Set Y}{f:X→Y}{J:(Time→Y)→G}
    (c : ContinuousOn f U)(d : MapsTo f U V) :
   transportValues U (fun p => J (f∘p)) x y ⊆ transportValues V J (f x) (f y) := by
    rintro _ ⟨_, p, rfl, rfl, rfl⟩
    exact ⟨_, p.comp_right c d, rfl, rfl, rfl⟩

omit [Group G] in lemma transportValues_mono {U':Set X}(s:U⊆U'):
   transportValues U H x y ⊆ transportValues U' H x y := by
    rintro _ ⟨_, p, rfl, rfl, rfl⟩
    exact ⟨_, p.mono s, rfl, rfl, rfl⟩

notation:72 x:73 " ◩ " y:72 => MulAut.conj x y

@[simp] lemma conj_one (a : G) : 1 ◩ a = a := by simp

lemma conj_mul (a b c : G) : (a*b) ◩ c = a ◩ b ◩ c := by rw[map_mul];rfl

lemma PathCharacter.conj_mem (h : PathCharacter U H) (i : a ∈ transportValues U H x y)
    (j : b ∈ transportValues U H y y) :
    a ◩ b ∈ transportValues U H x x := h.chain (h.chain i j) (h.inv_mem i)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! A separating path character. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

def LoopClass (b : X) := Path.Homotopic.Quotient b b

private abbrev PathClass (x y : X) := Path.Homotopic.Quotient x y

open Path.Homotopic.Quotient

instance (b : X) : Group (LoopClass b) where
 mul := Path.Homotopic.Quotient.trans
 one := refl b
 inv := Path.Homotopic.Quotient.symm
 mul_assoc := trans_assoc
 one_mul := refl_trans
 mul_one := trans_refl
 inv_mul_cancel := symm_trans

def closePathClass {b x y} (a : PathClass (X := X) b x) (c : PathClass b y)
    (d : PathClass x y) : LoopClass b :=
 a.trans (d.trans c.symm)

open Classical in
def transportClass (b : X) {x y : X} (p : Path x y) :=
 if w : Joined b x then
   closePathClass (mk w.somePath) (mk (w.trans ⟨p⟩).somePath) (mk p)
 else 1

lemma transportClass_trans (b : X) {x y z} (p : Path x y) (q : Path y z) :
   transportClass b (p.trans q) = transportClass b p * transportClass b q := by
 by_cases w : Joined b x
 · unfold transportClass
   rw [dite_eq_left w, dite_eq_left w, dite_eq_left (w.trans ⟨p⟩)]
   let X' := mk w.somePath
   let Y := mk (w.trans ⟨p⟩).somePath
   let Z := mk ((w.trans ⟨p⟩).trans ⟨q⟩).somePath
   change X'.trans (((mk p).trans (mk q)).trans Z.symm) =
     (X'.trans ((mk p).trans Y.symm)).trans (Y.trans ((mk q).trans Z.symm))
   simp only [trans_assoc]
   rw [← trans_assoc Y.symm, symm_trans, refl_trans]

 · have : ¬Joined b y := fun m => w (m.trans ⟨p.symm⟩)
   simp [transportClass, this, w]

lemma transportClass_detect (b : X) {x y : X} (w : Joined b x)
   (p q : Path x y) :
   transportClass b p = transportClass b q ↔ mk p = mk q := by
 unfold transportClass
 rw [dite_eq_left w, dite_eq_left w]
 let X' := mk w.somePath
 let Y := mk (w.trans ⟨p⟩).somePath
 change X'.trans ((mk p).trans Y.symm) = X'.trans ((mk q).trans Y.symm) ↔ _
 constructor
 · intro d
   have z := congr_arg (fun m => X'.symm.trans (m.trans Y)) d
   simp only [trans_assoc, symm_trans, trans_refl] at z
   rw [← trans_assoc, symm_trans, refl_trans, ←trans_assoc, symm_trans, refl_trans] at z
   exact z
 exact fun e => by rw [e]

open Classical in
def basedCharacter (b : X) (p : Time → X) : LoopClass b :=
   if c : Continuous p then transportClass b (toPath (U := univ) ⟨c, by simp⟩)
   else 1

lemma basedCharacter_eq (b : X) {x y} (p : Path x y) :
    basedCharacter b p = transportClass b p := by
 obtain ⟨⟨p, c⟩, rfl, rfl⟩ := p
 exact dite_eq_left c

lemma transportClass_refl (b x : X) : transportClass b (.refl x) = 1 := by
  unfold transportClass; split
  · unfold closePathClass
    rename_i w
    let X' := mk w.somePath
    change X'.trans ((refl x).trans X'.symm) = refl b
    rw [refl_trans, trans_symm]
  rfl

lemma transportClass_h (b : X) {x y} {p q : Path x y} (s : Path.Homotopy p q) :
   transportClass b p = transportClass b q := by
 by_cases i : Joined b x
 · exact (transportClass_detect b i _ _).mpr (Quotient.sound ⟨s⟩)
 simp [transportClass, i]

abbrev TimeSquare := Time × Time

def bottomPath : Path ((0, 0) : TimeSquare) (1, 0) :=
 ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩

def rightPath : Path ((1, 0) : TimeSquare) (1, 1) :=
 ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩

def leftPath : Path ((0, 0) : TimeSquare) (0, 1) :=
 ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩

def topPath : Path ((0, 1) : TimeSquare) (1, 1) :=
 ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩

lemma homotopy_of_square {x y : TimeSquare} (p q : Path x y) {f : TimeSquare → X}
   (c : Continuous f) : Nonempty (Path.Homotopy (p.map c) (q.map c)) :=
 ⟨{ toFun := fun z => f (subinterval (p z.2).1 (q z.2).1 z.1, subinterval (p z.2).2 (q z.2).2 z.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp
    prop' := by
     rintro t _ (rfl|e)
     · simp
     · obtain rfl := (show _ = _ from e)
       simp
 }⟩

lemma basedCharacter_pathCharacter (b : X) : PathCharacter univ (basedCharacter b) := by
 refine ⟨fun x _ => (basedCharacter_eq b (.refl x)).trans (transportClass_refl _ _), ?_⟩
 intro p a
 obtain ⟨t⟩ := homotopy_of_square (bottomPath.trans rightPath) (leftPath.trans topPath) a.continuous
 have e := transportClass_h b t
 rw [Path.map_trans, Path.map_trans, transportClass_trans, transportClass_trans,
    ←basedCharacter_eq, ←basedCharacter_eq, ←basedCharacter_eq, ←basedCharacter_eq] at e
 exact e

/-- Equality of parallel transports. -/
def SameTransport (U : Set X) (p q : Time → X) :=
    ∀ {G : Type} [Group G], ∀ H, PathCharacter (G := G) U H → H p = H q

def TrivialTransport (U : Set X) (p : Time → X) :=
  ∀ {G : Type} [Group G], ∀ H, PathCharacter (G := G) U H → H p = 1

lemma pathHomotopic_of_sameTransport {x y : X} {p q : Path x y}
    (e : SameTransport univ p q) : Path.Homotopic p q := by
 have i := e (basedCharacter x) (basedCharacter_pathCharacter x)
 rw [basedCharacter_eq, basedCharacter_eq] at i
 exact Path.Homotopic.Quotient.exact ((transportClass_detect _ (Joined.refl x) _ _).mp i)

variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

structure PathSquare (U : Set X) (p q : Time → X) (r : TimeSquare → X) :
    Prop extends ContinuousInto r U where
 left : ∀ t, r (0, t) = p t
 right : ∀ t, r (1, t) = q t
 start : ∀ t, r (t, 0) = p 0
 finish : ∀ t, r (t, 1) = p 1

theorem exists_pathHomotopy {p q : Time → X}
    (a : ContinuousInto p univ) (b : ContinuousInto q univ) (l : p 0 = q 0) (r : p 1 = q 1)
    (e : SameTransport univ p q) : ∃ u, PathSquare univ p q u := by
 obtain ⟨t⟩ := pathHomotopic_of_sameTransport (p := toPath a) (q := (toPath b).cast l r) e
 exact ⟨t, ⟨⟨t.continuous, by simp⟩,
 t.map_zero_left, t.map_one_left,
    fun s => t.prop' s 0 (mem_insert _ _),fun s => t.prop' s 1 (by simp)⟩⟩

open Classical in
theorem SameTransport.pathSquare {p q : Time → X} (e : SameTransport U p q)
    (a : ContinuousInto p U) (b : ContinuousInto q U) (l : p 0 = q 0) (r : p 1 = q 1) :
    ∃ u, PathSquare U p q u := by
 let F : X → U := fun x => if i : x ∈ U then ⟨x, i⟩ else ⟨p 0, a.mem _⟩
 have j (x) (n:x ∈ U) : (F x).val = x := by simp [F,n]
 have c : ContinuousOn F U :=
    (IsEmbedding.subtypeVal.continuousOn_iff).mpr (continuousOn_id.congr j)
 obtain ⟨u, w⟩ := exists_pathHomotopy (a.comp_right c (mapsTo_univ F U))
   (b.comp_right c (mapsTo_univ F U)) (congr_arg F l) (congr_arg F r)
     fun h m => e _ (m.pullback c (mapsTo_univ F U))
 exact ⟨Subtype.val ∘ u, ⟨⟨continuous_subtype_val.comp w.continuous, fun z => (u z).prop⟩,
    fun z => (congr_arg _ (w.left z)).trans (j _ (a.mem _)),
    fun z => (congr_arg _ (w.right z)).trans (j _ (b.mem _)),
    fun z => (congr_arg _ (w.start z)).trans (j _ (a.mem _)),
    fun z => (congr_arg _ (w.finish z)).trans (j _ (a.mem _))⟩⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Regular chord constraints. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]
variable {U : Set X} {G : Type} [Group G] {H : (Time → X) → G}

structure ConjugateCommutes (A B : Set X) (H : (Time→X)→G) (x y : X) (g : G) : Prop where
 commute : ∀{a b}, a ∈ transportValues A H x x → b ∈ transportValues B H y y→Commute a (g ◩ b)

variable {A B D E : Set X} {x y s t : X} {g u d e : G}

lemma ConjugateCommutes.of_transport_subset (c : ConjugateCommutes A B H x y g)
   (i : transportValues D H x x ⊆ transportValues A H x x)
   (j : transportValues E H y y ⊆ transportValues B H y y) :
   ConjugateCommutes D E H x y g := ⟨fun a b => c.commute (i a) (j b)⟩

lemma ConjugateCommutes.transfer (c : ConjugateCommutes A B H x y g)
 (h : PathCharacter U H)(l : A ⊆ U)(m : B ⊆ U)
 (i : d ∈ transportValues A H x s)(j : e ∈ transportValues B H y t)
 (z : d*u = g*e) :
 ConjugateCommutes A B H s t u := by
   constructor
   intro a b v w
   have k := c.commute ((h.mono l).conj_mem i v) ((h.mono m).conj_mem j w)
   rw[←conj_mul, ←z, conj_mul] at k
   exact (MulAut.conj d).injective (by rw[map_mul, map_mul];exact k.eq)

variable {f : Time→X} {a b r s : Time}

lemma subinterval_in (a b t : Time) : subinterval a b t ∈ uIcc a b := by
  apply convex_Icc (𝕜 := ℝ) ((min a b).val) ((max a b).val)
      (x := a.val) (y := b.val)
      ⟨show min a b ≤ a from min_le_left .., show a ≤ max a b from le_max_left ..⟩
      ⟨show min a b ≤ b from min_le_right .., show b ≤ max a b from le_max_right ..⟩
      (sub_nonneg.mpr t.prop.2) t.prop.1 (by ring)

abbrev innerTimes := Ioo (0 : Time) 1

lemma segment_mapsTo (x : a ∈ innerTimes) (y : b ∈ innerTimes) (t : Time) :
    subinterval a b t ∈ innerTimes :=
 ordConnected_Ioo.uIcc_subset x y (subinterval_in a b t)

structure AdmissibleChord (U : Set X) (f : Time→X) : Prop where
 continuous : Continuous f
 start : f 0 ∉ U
 finish : f 1 ∉ U
 mapsTo_interior : MapsTo f innerTimes U

lemma AdmissibleChord.supported_segment (k : AdmissibleChord U f) (p : a ∈ innerTimes)
    (q : b ∈ innerTimes) :
    ContinuousInto (f ∘ subinterval a b) U :=
   ⟨k.continuous.comp (by fun_prop), fun t => k.mapsTo_interior (segment_mapsTo p q t)⟩

lemma AdmissibleChord.concat_transport (k : AdmissibleChord U f) (h : PathCharacter U H)
  (p : a ∈ innerTimes)(q : b ∈ innerTimes)(l : r ∈ innerTimes) :
  H (f ∘ subinterval a b)* H (f ∘ subinterval b r) = H (f ∘ subinterval a r) := by
  have w := h.square (show ContinuousInto (fun s : Time×Time =>
    f (subinterval (subinterval a b s.1) (subinterval a r s.1) s.2)) U from
     ⟨k.continuous.comp (by fun_prop),fun s=>k.mapsTo_interior (segment_mapsTo (segment_mapsTo p q _) (segment_mapsTo p l _) _)⟩)
  simpa only[subinterval_l, subinterval_r, subinterval_self, h.const _ (k.mapsTo_interior p),
      one_mul, comp_def] using w

structure SegmentCommutes (U A B : Set X) (H : (Time→X)→G) (f : Time→X) (a b : Time) : Prop extends
 ConjugateCommutes (U∩A) (U∩B) H (f a) (f b) (H (f∘subinterval a b)) where

structure EndpointSegment (A : Set X) (f : Time→X) (e a : Time) : Prop where
 interior : a ∈ innerTimes
 mapsTo : MapsTo f (uIcc e a) A

def ChordCommutes (U : Set X) (H : (Time→X)→G) (f : Time→X) : Prop :=
 ∃A∈𝓝 (f 0), ∃B∈𝓝 (f 1), ∃a b : Time, EndpointSegment A f 0 a ∧ EndpointSegment B f 1 b ∧
   SegmentCommutes U A B H f a b

omit [TopologicalSpace X] in lemma EndpointSegment.start {e}(p:EndpointSegment A f e a):f e∈A:=p.mapsTo left_mem_uIcc

omit [Group G] in lemma EndpointSegment.transport_in_patch
  {e} (p : EndpointSegment A f e a) (q : EndpointSegment A f e r) (k : AdmissibleChord U f) :
  H (f ∘ subinterval a r) ∈ transportValues (U∩A) H (f a) (f r) := by
  have v := k.supported_segment p.interior q.interior
  exact ⟨_, ⟨v.continuous, fun t => ⟨v.mem t,
   (uIcc_subset_uIcc_union_uIcc (b := e) (subinterval_in a r t)).elim
     (fun i=>p.mapsTo (uIcc_comm a e ▸ i)) (fun i=>q.mapsTo i)⟩⟩,by simp,by simp,rfl⟩

lemma SegmentCommutes.slide (t : SegmentCommutes U A B H f a b) (k : AdmissibleChord U f)
    (h : PathCharacter U H)
  (p : EndpointSegment A f 0 a)(q : EndpointSegment B f 1 b)
  (j : EndpointSegment A f 0 r)(l : EndpointSegment B f 1 s) :
  SegmentCommutes U A B H f r s := by
   exact ⟨t.toConjugateCommutes.transfer h inter_subset_left inter_subset_left
       (p.transport_in_patch j k) (q.transport_in_patch l k)
     ((k.concat_transport h p.interior j.interior l.interior).trans
       (k.concat_transport h p.interior q.interior l.interior).symm)⟩

instance projectTangent_bot (r : Time) : NeBot (𝓝[innerTimes] r) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  unfold innerTimes
  rw [closure_Ioo zero_ne_one]
  exact r.prop

lemma projectTangent_near (c : Continuous f) {e : Time}
  (i : A∈𝓝 (f e)) :
  ∀ᶠu in 𝓝[innerTimes] e, EndpointSegment A f e u := by
  let : LocallyPathConnectedSpace Time := Convex.locallyPathConnectedSpace ℝ (convex_Icc ..)
  obtain ⟨P, ⟨l, w⟩, t⟩ := (locallyConnectedSpace_iff_connected_basis.mp inferInstance e).mem_iff.mp
     (c.tendsto e i)
  filter_upwards[self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds l] with y z j
  exact ⟨z, fun _ u => t (w.ordConnected.uIcc_subset (mem_of_mem_nhds l) j u)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

structure GroupTransport (X : Type) where
 G : Type
 [group : Group G]
 eval : (Time→X)→G

attribute [instance] GroupTransport.group

structure CommutatorTest (X : Type) where
 path : Time→X
 left : Set X
 right : Set X

variable {G : Type} [Group G] {H : (Time→X)→G}

def CommutatorTest.tests (f : CommutatorTest X) (H : (Time→X)→G) :=
 ConjugateCommutes f.left f.right H (f.path 0) (f.path 1) (H f.path)

variable {I : Type}
open Classical

def groupGerm (m : Filter I) {G : I→Type}[∀i, Group (G i)] (p : (i : I)→G i) :
      Germ m ((i : I)→G i) :=
   (fun i => MonoidHom.mulSingle G i (p i))

def limitingCharacter (m : Filter I) (w : I→GroupTransport X) (p : Time→X) :
    Germ m ((i : I)→(w i).G) :=
   groupGerm m (fun i => (w i).eval p)

variable {m : Filter I} {w : I→GroupTransport X}

lemma groupGerm_eq_one {G : I→Type}[∀i, Group (G i)] {p : ∀i, G i} :
   groupGerm m p = 1 ↔ ∀ᶠi in m, p i = 1 := by
   rw [groupGerm, ←Germ.coe_one, Germ.coe_eq]
   have t (i : I) : MonoidHom.mulSingle G i (p i) = 1 ↔ p i = 1 :=
     map_eq_one_iff _ (Pi.mulSingle_injective _)
   simp only[EventuallyEq, Pi.one_apply, t]

variable {U : Set X}

def EventuallyCharacters (U : Set X) (m : Filter I) (w : I→GroupTransport X) : Prop :=
   ∀L, IsCompact L→ L ⊆ U→∀ᶠi in m, PathCharacter L (w i).eval

lemma EventuallyCharacters.pathCharacter (a : EventuallyCharacters U m w) :
    PathCharacter U (limitingCharacter m w) := by
 constructor
 · intro x i
   exact groupGerm_eq_one.mpr ((a _ isCompact_singleton (singleton_subset_iff.mpr i)).mono
       fun _ v => v.const _ rfl)
 intro p v
 unfold limitingCharacter groupGerm
 rw[←Germ.coe_mul, ←Germ.coe_mul, Germ.coe_eq]
 filter_upwards [a _ (isCompact_range v.continuous) (range_subset_iff.mpr v.mem)] with i r
 simp only [Pi.mul_apply]
 rw [←map_mul, ←map_mul,
      r.square (show ContinuousInto p (range p) from ⟨v.continuous, mem_range_self⟩)]

lemma limitingCharacter_test {p : CommutatorTest X}
 (a : ∀ᶠi in m, p.tests (w i).eval) :
  p.tests (limitingCharacter m w) := by
 constructor
 rintro _ _ ⟨x, b, c, s, rfl⟩ ⟨y, d, e, t, rfl⟩
 change Commute (limitingCharacter m w x) (limitingCharacter m w p.path * limitingCharacter m w y *
     (limitingCharacter m w p.path)⁻¹)
 unfold limitingCharacter groupGerm Commute SemiconjBy
 simp only [←Germ.coe_inv, ←Germ.coe_mul, Germ.coe_eq]
 filter_upwards[a] with i j
 have u := j.commute (a := (w i).eval x) (b := (w i).eval y)
    ⟨_, b, c, s, rfl⟩ ⟨_, d, e, t, rfl⟩
 simpa only[Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, MulAut.conj_apply] using
    (u.map (MonoidHom.mulSingle (fun i => (w i).G) i)).eq

def ChordsSuffice (U : Set X) (i : I→CommutatorTest X) (T : Set (Time→X)) (R : Set I) : Prop :=
 ∀ {G : Type} [Group G] (H : (Time→X)→G), PathCharacter U H→
   (∀ r ∈ R, (i r).tests H)→∀p ∈ T, H p = 1

lemma exists_failed_test {T : Set (Time→X)} {i : I→CommutatorTest X}
  {R : Set I}(t:¬ChordsSuffice U i T R) :
   ∃w : GroupTransport X, PathCharacter U w.eval ∧ (∀r ∈ R, (i r).tests w.eval) ∧ ¬∀p ∈ T,
     w.eval p = 1 := by
   by_contra! a
   exact t fun {G} u H m v => a ⟨G, H⟩ m v

theorem finite_chordsSuffice {i : I→CommutatorTest X} {T : Set (Time→X)}
  (s : T.Finite) (k : ChordsSuffice U i T univ) :
   ∃R : Finset I, ChordsSuffice U i T (↑R) := by
  by_contra! a
  choose w j m n using fun r => exists_failed_test (a r)
  have p : EventuallyCharacters U atTop w := fun _ _ u => .of_forall fun r => (j r).mono u
  have b := k _ p.pathCharacter (fun r _ =>
     limitingCharacter_test ((eventually_ge_atTop ({r} : Finset I)).mono fun d l => m d r (l (Finset.mem_singleton_self _))))
  have q : ∀ᶠr in atTop, ∀f ∈ T, (w r).eval f = 1 :=
    (eventually_all_finite s).mpr fun f i => groupGerm_eq_one.mp (b f i)
  obtain ⟨d, z⟩ := q.exists
  exact n d z

def KillsPaths (W : Set X) (T : Set (Time→X)) : Prop :=
   ∀{G : Type}[Group G](H : (Time→X)→G), PathCharacter W H→∀p ∈ T, H p = 1

def TestHolds (W : Set X) (A : CommutatorTest X) : Prop :=
   ∀{G : Type}[Group G](H : (Time→X)→G), PathCharacter W H→A.tests H

instance : Inhabited (GroupTransport X) := ⟨⟨ℤˣ, fun _ => 1⟩⟩

lemma exists_nontrivial_transport {R : Set (Set X)} {T : Set (Time→X)} :
   ∃W, ∃w : GroupTransport X, (¬∀V ∈ R, KillsPaths V T)→W ∈ R ∧ PathCharacter W w.eval∧¬∀p ∈ T,
     w.eval p = 1 := by
   by_cases d : ∀V ∈ R, KillsPaths V T
   · exact ⟨∅, default, fun a => (a d).elim⟩
   unfold KillsPaths at d
   push Not at d
   obtain ⟨V, i, G, x, H, k, y⟩ := d
   exact ⟨V, ⟨G, H⟩, fun _ => ⟨i, k, by push Not;exact y⟩⟩

/-- A limiting commutation argument for families of local replacements. -/
theorem eventually_killsPaths
 {R : I→Set (Set X)} {J : Type} {A : J→CommutatorTest X}
 {T : Set (Time→X)}
 (s : T.Finite)(l : ChordsSuffice U A T univ)
 (pres : ∀C, IsCompact C→C ⊆ U→∀ᶠi in m, ∀V ∈ R i, C ⊆ V)
 (laws : ∀j, ∀ᶠi in m, ∀V ∈ R i, TestHolds V (A j)) :
  ∀ᶠi in m, ∀V ∈ R i, KillsPaths V T := by
  choose W w y using fun i => exists_nontrivial_transport (R := R i) (T := T)
  by_contra d
  let b:Filter I:=m ⊓ 𝓟 {i|¬∀V∈R i,KillsPaths V T}
  have : NeBot b := frequently_iff_neBot.mp (not_eventually.mp d)
  have bad : ∀ᶠi in b, W i ∈ R i ∧ PathCharacter (W i) (w i).eval∧¬∀p ∈ T, (w i).eval p = 1 := by
    exact ((show ∀ᶠi in 𝓟 {i|¬∀V∈R i,KillsPaths V T},
          ¬∀V∈R i,KillsPaths V T from by simp).filter_mono
          (show b ≤ _ from inf_le_right)).mono y
  have sub : b ≤ m := inf_le_left
  have a : EventuallyCharacters U b w := fun c d e =>
    (bad.and ((pres c d e).filter_mono sub)).mono fun _ v =>
      v.1.2.1.mono (v.2 _ v.1.1)
  have q :=
    l _ a.pathCharacter (fun j _ => limitingCharacter_test
        ((bad.and ((laws j).filter_mono sub)).mono
     fun _ z => z.2 _ z.1.1 _ z.1.2.1))
  have t : ∀ᶠi in b, ∀f ∈ T, (w i).eval f = 1 :=
    (eventually_all_finite s).mpr fun f r => groupGerm_eq_one.mp (q f r)
  obtain ⟨_, v, n⟩ := (bad.and t).exists
  exact v.2.2 n

end

end OAI.Geometry.DifferentialTopology.Surgery
