module
public import OAI.NumberTheory.HeckeWeil.AR.Tra
public import OAI.NumberTheory.HeckeWeil.G.Mix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Moving a web to infinity

A coherent choice of directions gives the web of transverse spaces.
-/

open OAI.NumberTheory.HeckeWeil.AR Tra Filter Web
open scoped Topology

lemma tail_id {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℝ → X} {x y} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (h : ∀ t, f t = g t) : x = y :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (.of_forall h)

section
variable {X Y : Type*} [Cat X] [Cat Y] {d : Tits X} {e : Tits Y}
    {f : X → Y} (hf : Isometry f) (he : ∀ u, f (d u) = e u)
include hf he

lemma _root_.Isometry.gflow (x : X) (s : ℝ) : f (flow d x s) = flow e (f x) s :=
  tail_id ((hf.continuous.tendsto _).comp (tendsto_flow ..)) (tendsto_flow ..)
    fun u => by simp [hf.map_chord, he]

lemma tgood {p : ℝ → X} (hp : Good d p) : Good e (fun t => f (p t)) :=
  fun _ h => (hp _ h).mono fun s hs t ht => by
    rw [← hf.gflow he, hf.dist_eq]
    exact hs t ht

lemma tlim {p : ℝ → X} {a : Tra d} (hp : Lim p a) :
    Lim (fun t => f (p t)) (point e (fun t => f (a.rep t))) :=
  (tgood hf he a.lim_rep.good).lim_point.congr_dist
    (by simpa [hf.dist_eq] using a.lim_rep.dist_zero hp)

end

variable {F : Frame} {A B : F} {W : Web F}

lemma ten_flow [CompleteCat W] {d : Tits (W A)} {e : Tits (W B)}
    {f : Tits (W (A ▣ B))} (hf : ∀ t, d t ⊗ᵍ e t = f t) (x : W A) (y : W B) (s : ℝ) :
    flow d x s ⊗ᵍ flow e y s = flow f (x ⊗ᵍ y) s :=
  tail_id ((tendsto_flow ..).gten (tendsto_flow ..)) (tendsto_flow ..) fun t => by
    rw [ten_chord, hf]

/-- A coherent centered choice of directions. -/
structure Horizon (W : Web F) [CompleteCat W] where
  D : ∀ A, Tits (W A)
  D_act {A B : F} (g : A ⟶ᵍ B) (t : ℝ) : g ▷ᵍ D A t = D B t
  D_ten (A B : F) (t : ℝ) : D A t ⊗ᵍ D B t = D (A ▣ B) t
  D_center (A : F) (t : ℝ) : Center (D A t)

namespace Horizon

section
variable [CompleteCat W] (H : Horizon W)

lemma D_unit (t : ℝ) : H.D F.unit t = 0 := by
  apply (isometry_ten_l (H.D F.unit t)).injective
  apply (W.act_isometry (F.unitor _)).injective
  simp only [D_ten, D_act, act_unitor]

variable {x : ℝ → W A} {y : ℝ → W B}

def ac (g : A ⟶ᵍ B) (a : Tra (H.D A)) : Tra (H.D B) :=
  point _ (fun t => g ▷ᵍ a.rep t)

def tn (a : Tra (H.D A)) (b : Tra (H.D B)) : Tra (H.D (A ▣ B)) :=
  point _ (fun t => a.rep t ⊗ᵍ b.rep t)

lemma goodTen (hx : Good (H.D A) x) (hy : Good (H.D B) y) :
    Good (H.D (A ▣ B)) (fun t => x t ⊗ᵍ y t) := by
  intro ε h
  filter_upwards [hx _ (half_pos h), hy _ (half_pos h)] with s h1 h2 t ht
  rw [← ten_flow (H.D_ten A B)]
  exact (dist_ten_le ..).trans_lt (by simpa using add_lt_add (h1 t ht) (h2 t ht))

variable {H}

lemma la {a : Tra (H.D A)} (hx : Lim x a) (g : A ⟶ᵍ B) :
    Lim (fun t => g ▷ᵍ x t) (H.ac g a) :=
  tlim (W.act_isometry g) (H.D_act g) hx

lemma ltensor {a : Tra (H.D A)} {b : Tra (H.D B)} (hx : Lim x a) (hy : Lim y b) :
    Lim (fun t => x t ⊗ᵍ y t) (H.tn a b) :=
  (H.goodTen a.lim_rep.good b.lim_rep.good).lim_point.congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_ten_le ..)
      (by simpa using (a.lim_rep.dist_zero hx).add (b.lim_rep.dist_zero hy)))

/-- Web of transverse spaces. -/
@[implicit_reducible] def web (H : Horizon W) : Web F where
  Pt A := Tra (H.D A)
  act := H.ac
  ten := H.tn
  act_id a := (la a.lim_rep _).eq a.lim_rep fun _ => act_id ..
  act_seq g h a := (la a.lim_rep _).eq (la (la a.lim_rep g) h) fun _ => act_seq ..
  act_par g h a b := (la (ltensor a.lim_rep b.lim_rep) _).eq
    (ltensor (la a.lim_rep g) (la b.lim_rep h)) fun _ => act_par ..
  act_swap a b := (la (ltensor a.lim_rep b.lim_rep) _).eq
    (ltensor b.lim_rep a.lim_rep) fun _ => act_swap ..
  act_assoc a b c := (la (ltensor (ltensor a.lim_rep b.lim_rep) c.lim_rep) _).eq
    (ltensor a.lim_rep (ltensor b.lim_rep c.lim_rep)) fun _ => act_assoc ..
  act_unitor a := (la (ltensor a.lim_rep lim_zero) _).eq a.lim_rep fun _ => by
    rw [D_unit, act_unitor]
  act_zero g := (la lim_zero g).eq lim_zero (H.D_act g)
  dist_act g a b := tail_id ((la a.lim_rep g).dist (la b.lim_rep g))
    (a.lim_rep.dist b.lim_rep) fun _ => dist_act ..
  ten_zero A B := (ltensor lim_zero lim_zero).eq lim_zero (H.D_ten A B)
  dist_ten_r a b c := tail_id ((ltensor a.lim_rep c.lim_rep).dist (ltensor b.lim_rep c.lim_rep))
    (a.lim_rep.dist b.lim_rep) fun _ => dist_ten_r ..

variable (H)

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tra.Lim.gact
    {a : H.web A} (hx : Lim x a) (g : A ⟶ᵍ B) :
    Lim (fun t => g ▷ᵍ x t) (g ▷ᵍ a) :=
  la hx g

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tra.Lim.gten
    {a : H.web A} {b : H.web B} (hx : Lim x a) (hy : Lim y b) :
    Lim (fun t => x t ⊗ᵍ y t) (a ⊗ᵍ b) :=
  ltensor hx hy

/-- Projection in web notation. -/
abbrev project (x : W A) : H.web A := proj (H.D A) x

/-- Longitudinal translation in web notation. -/
abbrev glide (a : H.web A) (s : ℝ) : H.web A := slide a s

lemma glim (x : W A) : Lim (flow (H.D A) x) (H.project x) := lim_proj _ _

lemma project_act (g : A ⟶ᵍ B) (x : W A) :
    H.project (g ▷ᵍ x) = g ▷ᵍ H.project x :=
  (((H.glim x).gact H g).eq (H.glim _) ((W.act_isometry g).gflow (H.D_act g) x)).symm

lemma project_ten (x : W A) (y : W B) :
    H.project (x ⊗ᵍ y) = H.project x ⊗ᵍ H.project y :=
  (((H.glim x).gten H (H.glim y)).eq (H.glim _) (ten_flow (H.D_ten A B) x y)).symm

lemma glide_act (g : A ⟶ᵍ B) (a : H.web A) (s : ℝ) :
    H.glide (g ▷ᵍ a) s = g ▷ᵍ H.glide a s :=
  ((a.lim_rep.gact H g).slide s).unique ((a.lim_rep.slide s).gact H g)

lemma glide_ten (a : H.web A) (b : H.web B) (s : ℝ) :
    H.glide (a ⊗ᵍ b) s = H.glide a s ⊗ᵍ H.glide b s :=
  ((a.lim_rep.gten H b.lim_rep).slide s).unique
    ((a.lim_rep.slide s).gten H (b.lim_rep.slide s))

instance : CompleteCat H.web where
  comparison A := (inferInstance : (Cat (Tra (H.D A)))).comparison
  complete A := (inferInstance : (Cat (Tra (H.D A)))).complete

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tra.Lim.center
    {a : H.web A} (hx : Lim x a) (hc : ∀ᶠ t in atTop, Center (x t)) : Center a :=
  tendsto_nhds_unique_of_eventuallyEq ((hx.gten H hx).size.pow 2)
    ((hx.size.pow 2).const_mul 2) (hc.mono fun t ht => by
      dsimp only
      rw [← D_ten, ht.dist_sq_ten (H.D_center A t), two_mul])

lemma center_flow {x : W A} (hx : Center x) (s : ℝ) : Center (flow (H.D A) x s) :=
  isClosed_center.mem_of_tendsto (tendsto_flow ..)
    (.of_forall fun t => hx.chord (H.D_center A t) _)

lemma center_glide_project {x : W A} (hx : Center x) (s : ℝ) :
    Center (H.glide (H.project x) s) :=
  ((H.glim x).slide s).center H (.of_forall fun _ => H.center_flow hx _)

lemma center_project {x : W A} (hx : Center x) : Center (H.project x) :=
  (H.glim x).center H (.of_forall fun _ => H.center_flow hx _)

@[simp] lemma project_zero : H.project (W.o A) = 0 := proj_zero _

@[simp] lemma center_glide_zero (s : ℝ) : Center (H.glide (H.web.o A) s) := by
  simpa only [project_zero] using H.center_glide_project (x := W.o A) center_zero s

lemma dist_glide (a b : H.web A) (s : ℝ) :
    dist (H.glide a s) (H.glide b s) = dist a b := dist_slide _ _ _

@[simp] lemma center_glide (a : H.web A) (s : ℝ) :
    Center (H.glide a s) ↔ Center a := by
  rw [center_iff_drift, center_iff_drift, drift_comm,
    ← (H.center_glide_zero s).drift_left, drift_comm]
  simp only [drift, coupling, ← glide_ten, dist_glide]

lemma tendsto_glide_project (a : H.web A) :
    Tendsto (fun t => H.glide (H.project (a.rep t)) (-t)) atTop (𝓝 a) :=
  a.lim_rep.tendsto_slide_proj

end

variable [Lat W] (H : Horizon W)
variable {x : ℝ → W A} {y : ℝ → W B}

instance : Lat H.web where
  kit A := LatKit.of (Tra (H.D A))
  rate_one A := (rate_tra (D := H.D A)).trans (Lat.rate_one A)
  act_inf g a b := ((a.lim_rep.inf b.lim_rep).gact H g).eq
    ((a.lim_rep.gact H g).inf (b.lim_rep.gact H g)) fun _ => Lat.act_inf ..
  act_shift g a s := ((a.lim_rep.shift s).gact H g).eq
    ((a.lim_rep.gact H g).shift s) fun _ => Lat.act_shift ..
  inf_ten a b c := ((a.lim_rep.inf b.lim_rep).gten H c.lim_rep).eq
    ((a.lim_rep.gten H c.lim_rep).inf (b.lim_rep.gten H c.lim_rep)) fun _ => Lat.inf_ten ..
  sup_ten a b c := ((a.lim_rep.sup b.lim_rep).gten H c.lim_rep).eq
    ((a.lim_rep.gten H c.lim_rep).sup (b.lim_rep.gten H c.lim_rep)) fun _ => Lat.sup_ten ..
  shift_ten a s b := ((a.lim_rep.shift s).gten H b.lim_rep).eq
    ((a.lim_rep.gten H b.lim_rep).shift s) fun _ => Lat.shift_ten ..

instance [AllTight W] : AllTight H.web where
  tight {A} a := AR.bt_tight (X := Tra (H.D A)) a

instance [Conic W] : Conic H.web where
  cone A := ConeKit.of (Tra (H.D A))

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tra.Lim.len {a : H.web A} (hx : Lim x a) :
    Tendsto (fun t => len (x t)) atTop (𝓝 (len a)) := by
  simpa only [fun t => (H.D_center A t).len_zero, sub_zero] using hx.len_sub

lemma len_glide (a : H.web A) (s : ℝ) : len (H.glide a s) = len a :=
  tendsto_nhds_unique ((a.lim_rep.slide s).len H)
    ((a.lim_rep.len H).comp (tendsto_atTop_add_const_right _ s tendsto_id))

lemma len_project (x : W A) : len (H.project x) = len x := proj_len _ _

lemma project_shift (x : W A) (t : ℝ) :
    H.project (shift x t) = shift (H.project x) t := proj_shift ..

lemma glide_shift (a : H.web A) (s t : ℝ) :
    H.glide (shift a t) s = shift (H.glide a s) t := slide_shift ..

instance [TrivialCenter W] : TrivialCenter H.web where
  center {A} a ha := by
    have hh : Center (dev a) :=
      Tra.induction (P := fun a : H.web A => Center (dev a)) a
        ((isClosed_center (W := H.web) (A := A)).preimage continuous_dev) fun x s => by
          change Center (dev (H.glide (H.project x) s))
          rw [dev, len_glide, len_project, ← glide_shift, center_glide, ← project_shift]
          exact H.center_project (center_dev x)
    simpa [dev, ha] using hh

end OAI.NumberTheory.HeckeWeil.G.Horizon
