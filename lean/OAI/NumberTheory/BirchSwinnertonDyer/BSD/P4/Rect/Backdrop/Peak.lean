module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Negative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Resolutions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ArithRate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic

/-!
# Geometry of sweeps and cuts, at one backdrop

`Backdrop.hut D w s` is the displayed star ribbon, with word `w`.
Use a fixed `w` at each root. This includes, in particular, the
`play` ribbons for fixed cutoff.

* A shrinking cube gives a `Squeeze` and hence a summit.
* An insertion cube gives a `Bloom`; if each added displayed
  spoke has mass larger than the displayed base width, this is `Negative`.
* A binary cut gives a valley (the paid guard from `ScaleCost`).

No hypotheses on scales; the mass test has a convenient form in
the standard case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

open P3.Stars Ribbon Real

variable {C : Context} (D : Backdrop C)

/-- Displayed ribbon. -/
abbrev hut (w : Wrd Unit) (s : Scene) :=
  (D.loom s).tag w

lemma hut_prim (Y : Primary) (s : Scene) (c : ℝ) :
    D.hut (.ins (.plus Y) () (D.cut s.root c)) s = D.play Y s c := rfl

variable (w : Wrd Unit)

lemma hut_valid {s : Scene} (h : Here C s.face) :
    (D.hut w s).Valid C :=
  (D.ribbon_valid (s := D.star s) h).tag _

lemma hut_axes (s : Scene) : (D.hut w s).axes C = D.foot s.face := rfl

lemma hut_leaf (s : Scene) (i : ℝ) :
    i ∈ (D.hut w s).leaves ↔ s.Leaf i := Ribbon.mem_leaves _

lemma hut_camp {s : Scene} (h : Here C s.face) :
    Camp C (0 : Unit → ℝ) (fun _ => D.foot s.face) (fun _ => D.hut w s) :=
  ⟨Ctrl.const _ (D.hut_valid w h),fun _ => le_rfl⟩

lemma basecamp_foot (a) : Basecamp (fun _ : Unit => D.foot a) :=
  ⟨_,fun _ => (D.foot_finite _).cast_ncard_eq.ge⟩

lemma hut_trim {s t : Scene} {A : Set ℝ} (hr : s.root = t.root)
    (leaf : ∀ i, t.Leaf i ↔ s.Leaf i ∨ i ∈ A)
    (le : ∀ i, s.Leaf i → t.wind i ≤ s.wind i)
    (eq : ∀ i, s.Leaf i → i ∉ A → t.wind i = s.wind i) :
    Trim (D.hut w s) (D.hut w t) A where
  root := hr
  coeff := rfl
  base := rfl
  scale := congrArg D.factor hr
  mem i := by rw [D.hut_leaf,D.hut_leaf]; exact leaf i
  spoke_le i hi _ := by
    rw [D.hut_leaf] at hi
    change (D.star t).wind i () ≤ (D.star s).wind i ()
    rw [Lens.wind_star _ _ ((leaf i).mpr (.inl hi)).1,Lens.wind_star _ _ hi.1,hr]
    exact scaleWind_mono (le i hi) _ _ ()
  spoke i hi h := by
    rw [D.hut_leaf] at hi
    funext _
    change (D.star t).wind i () = (D.star s).wind i ()
    rw [Lens.wind_star _ _ ((leaf i).mpr (.inl hi)).1,Lens.wind_star _ _ hi.1,hr,eq i hi h]

variable {P : Scene → Prop} {J : Finset ℝ}

lemma squeeze (e : Shrinking P J) :
    Squeeze (fun t => D.hut w (e.stars.obj t)) id where
  inj := Set.injOn_id _
  active i m := (D.hut_leaf ..).mpr (e.leaf i m)
  trim r t l := by
    rw [Set.image_id]
    change Trim (D.hut w (e.base.shrink e.w r.val)) (D.hut w (e.base.shrink e.w t.val)) _
    refine D.hut_trim w rfl
      (fun i => ⟨Or.inl,fun h => h.elim id (fun a => e.leaf i (t.property a.1))⟩)
      (fun i _ => ?_) (fun i _ m => ?_)
    · by_cases h : i ∈ r.val
      · simp [Aster.shrink_wind,h,l h]
      simp [Aster.shrink_wind,h]
      split <;> [exact e.le i; exact le_rfl]
    · have : i ∈ t.val ↔ i ∈ r.val :=
        ⟨fun a => by_contra fun n => m ⟨a,n⟩,fun a => l a⟩
      simp [Aster.shrink_wind,this]

lemma summit_of_shrinking (e : Shrinking P J) (h : Here C e.base.face) :
    Summit C 0 (fun _ : Unit => D.foot e.base.face)
      (fun _ t => D.hut w (e.stars.obj t)) (fun _ => id) :=
  Summit.of_squeeze (D.basecamp_foot _)
    (fun t => D.hut_camp w (s := e.stars.obj t) h) (fun _ => D.squeeze w e)

section Insert
variable (e : Insertion P J)

private lemma fresh {i} (m : i ∈ J) : i ∉ e.base.face :=
  Finset.disjoint_right.mp e.disjoint m

lemma bloom :
    Bloom (fun t => D.hut w (e.stars.obj t)) id where
  inj := Set.injOn_id _
  fresh i m h := fresh e m ((D.hut_leaf ..).mp h).1
  trim r t l := by
    have eq : ∀ i, (e.base.put e.w r.val).Leaf i →
        (e.base.put e.w t.val).wind i = (e.base.put e.w r.val).wind i := by
      intro i hi
      rw [Aster.put_wind,Aster.put_wind]
      rcases (Aster.mem_put ..).mp hi.1 with m|m
      · have n : i ∉ t.val := fun h => fresh e (t.property h) m
        rw [ite_eq_right n,ite_eq_right (fun h => n (l h))]
      · rw [ite_eq_left (l m),ite_eq_left m]
    rw [Set.image_id]
    refine D.hut_trim w (s := e.base.put e.w r.val) (t := e.base.put e.w t.val)
      rfl (fun i => ?_) (fun i m => (eq i m).le) (fun i m _ => eq i m)
    simp only [Aster.Leaf,Aster.put_root,Aster.mem_put,Set.mem_sdiff,Finset.mem_coe]
    by_cases h : i ∈ t.val
    · have ne := ne_of_mem_of_not_mem e.base.root_mem (fresh e (t.property h))
      simp [fresh e (t.property h),h,Ne.symm ne]
      exact em _
    · simp [h,show i ∉ r.val from fun g => h (l g)]

lemma hut_spoke_super {s : Scene} {i ℓ bw} (m : i ∈ s.face)
    (h : Super ℓ bw (s.wind i)) :
    Super ℓ (D.factor i * bw) ((D.hut w s).star.spoke i) := by
  have h' : Super ℓ (D.factor i * bw) ((D.star s).wind i) := by
    rw [Lens.wind_star _ _ m]
    simpa only [exp_log (D.pos i)] using h.scale (log (D.factor i)) (log (D.factor s.root))
  obtain ⟨⟨a,b,l,sh⟩,r,g,k⟩ := h'
  exact ⟨⟨a,b,l,fun _ => sh ()⟩,r,g,fun _ => k ()⟩

lemma hut_mass_large {s : Scene} {i ℓ bw} (m : i ∈ s.face)
    (h : Super ℓ bw (s.wind i)) :
    D.factor i * bw < ((D.hut w s).star.spoke i).mass :=
  ((D.star s).uniform_valid i).mass_large (D.hut_spoke_super w m h)

lemma negative {ℓ bw} (he : e.Large ℓ bw)
    (hw : ∀ i ∈ J, D.width i ≤ D.factor i * bw i) :
    Negative (fun t => D.hut w (e.stars.obj t)) id := by
  refine ⟨D.bloom w e,fun i m => lt_of_le_of_lt (hw i m) ?_⟩
  have mm : i ∈ (e.base.put e.w J).face := (Aster.mem_put ..).mpr (.inr m)
  exact D.hut_mass_large w (s := e.base.put e.w J) (ℓ := ℓ) mm
     (by rw [Aster.put_wind,ite_eq_left m]; exact (he i m).1)

end Insert

lemma Standard.negative {D : Backdrop C} (h : D.Standard) (w : Wrd Unit)
    (e : Insertion P J) {ℓ : ℝ} (he : e.Large ℓ (fun _ => b₀)) :
    Negative (fun t => D.hut w (e.stars.obj t)) id :=
  D.negative w e he (fun i _ => (h i).le)

lemma valley (p : Site) (c : BinaryCut ℝ Unit)
    (hs : Rect.base.Short (200 * T₀) c.parent) (h : Here C c.parent.face) :
    Valley C 0 (fun _ : Unit => D.foot c.parent.face)
      (fun _ => D.hut w c.parent) (fun _ => D.hut w c.left)
      (fun _ => D.hut w c.right) (fun _ => D.hut w c.meet)
      (fun _ => c.i) (fun _ => D.pole c.parent.root (bar p c)) where
  bounded := D.basecamp_foot _
  top := D.hut_camp w h
  left := D.hut_camp w (s := c.left) h
  right := D.hut_camp w (s := c.right) h
  low := D.hut_camp w (s := c.meet) h
  fenced _ := D.toLens.fenced p c hs (D.hut w c.parent)
  guard := .const _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
