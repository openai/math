module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Action
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Single
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic

/-!
# Sample polynomials

Each sample is interpreted as a polynomial on each pattern,
interpolated linearly (PD domain). For regular samples this fits.
We keep the polynomial available even off the good locus; this makes
the ensuing trace functions everywhere continuous.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Eul Ori Sheet
open Equiv (Perm swap)

/-- Face carried by a frame position. -/
def Pos.face (x : Pos) : Face :=
  ⟨x.a,x.b,x.a_ne_b x⟩

@[simp] lemma Pos.shape (x : Pos) : x.face.shape = ⟨x.src,.M⟩ :=
  congrArg₂ Shape.mk (Pos.color_a x) (Pos.color_b x)

lemma marks_pos (x : Pos) : marks {x} = x.face.supp :=
  marks_singleton x

lemma marks_pair (x y : Pos) : marks {x,y} = x.face.supp ∪ y.face.supp := by
  rw [← marks_pos, ← marks_pos, ← marks_union,Finset.singleton_union]

@[simp] lemma Pos.disjoint {x y : Pos} : Disjoint x.face.supp y.face.supp ↔ x ≠ y := by
  simp [face,Face.supp]; exact ne_comm

lemma Pos.maps (x : Pos) (f) : x.face.Maps (f x).face (axisMap f) :=
  ⟨axisMap_a _ _,axisMap_b _ _⟩

def axisPerm (f : Perm Pos) : Perm ℕ :=
  { toFun := axisMap f
    invFun := axisMap f.symm
    left_inv := fun i => by rw [← Function.comp_apply (f:=axisMap _), ← axisMap_comp]; simp
    right_inv := fun i => by rw [← Function.comp_apply (f:=axisMap _), ← axisMap_comp]; simp }

@[simp] lemma coe_axisPerm (f) : (axisPerm f : ℕ → ℕ) = axisMap f := rfl

def recopyPerm (σ : Perm ℕ) : Perm Pos :=
  ⟨Pos.recopy σ, Pos.recopy σ.symm, recopy_rec_symm σ, recopy_symm_rec σ⟩

@[simp] lemma coe_recopyPerm (σ) : (recopyPerm σ : Pos → Pos) = Pos.recopy σ := rfl

namespace Sample

variable {p q : Finset Pos} {s t : Sample} {Ω Ω' : Set Pos}

/-- Reconstruction from the positive definite readouts for a pattern. -/
structure Reconstruction (p : Finset Pos) where
  get : Sample → Poly (HMat ℕ)
  shell (s : Sample) : (get s).Shell (marks p)
  cont (op : DiffOp (HMat ℕ)) : Continuous (fun s => (op • get s) 0)
  exact (s : Sample) {P : Poly (HMat ℕ)} : P.Shell (marks p) →
    (∀ U, U.PD (marks p) → P U = s.v (U - base p)) → get s = P

theorem recon (p : Finset Pos) : Nonempty (Reconstruction p) := by
  obtain ⟨J,_,a,w,ha,hw,ex⟩ := (Pen.pd_cone (marks p)).quadrature
  refine ⟨⟨fun s => ∑ j, s.v (a j - base p) • w j,
    fun s => .sum (fun j _ => (hw j).smul _), fun op => ?_, fun s P hP e => ?_⟩⟩
  · simp only [Finset.smul_sum,smul_comm op (_ : ℝ),Poly.sum_apply,Poly.smul_apply]
    exact continuous_finsetSum _ fun j _ => (continuous_v _).mul continuous_const
  · simpa only [e _ (ha _)] using (ex _ hP).symm

def reconstruction (p : Finset Pos) := Classical.choice (recon p)

/-- Sample polynomial. -/
def poly (s : Sample) (p : Finset Pos) : Poly (HMat ℕ) :=
  (reconstruction p).get s

lemma shell (s : Sample) (p) : (s.poly p).Shell (marks p) :=
  (reconstruction p).shell s

lemma continuous_op (op : DiffOp (HMat ℕ)) (p) :
    Continuous (fun s : Sample => (op • s.poly p) 0) :=
  (reconstruction p).cont _

/-- Basic properties of samples from pure frames. -/
structure Regular (s : Sample) (Ω : Set Pos) : Prop where
  eval {p : Finset Pos} {U} : (↑p : Set Pos) ⊆ Ω → U.PD (marks p) →
    s.poly p U = s.v (U - base p)
  sunny {p : Finset Pos} : (↑p : Set Pos) ⊆ Ω → (s.poly p).Sunny 0
  sw {x y U} : Sw Ω x y → Good Ω U → s.v (U.ren (swapAxes x y)) = s.v U
  mult : s.Multiplicative Ω

lemma Realized.regular {T : Tower} [T.Laws] {C : Sheet} [C.Linear KB] [C.Length]
    (h : s.Realized T C Ω) : Regular s Ω := by
  obtain ⟨F,h,rfl⟩ := h
  have g := h.ready.valid
  have e {p : Finset Pos} (hp : (↑p : Set Pos) ⊆ Ω) :
      (F.sample Ω).poly p = (F.pd p).ep Ob.rk := by
    refine (reconstruction p).exact _ (g.pd hp).shell fun U hu => ?_
    rw [(g.pd hp).ep hu, F.v_sample ((ok_sub_base.mpr hu).good hp)]
    rfl
  refine ⟨fun hp hu => ?_,fun hp => ?_, fun sw hu => ?_, h.mult⟩
  · rw [e hp,(g.pd hp).ep hu,F.v_sample ((ok_sub_base.mpr hu).good hp)]
    rfl
  · rw [e hp]; exact (g.pd hp).sunny
  · rw [F.v_sample (hu.swap sw), F.v_sample hu,g.r_swap sw hu]

lemma Regular.split (h : Regular s Ω) (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω)
    (d : Disjoint p q) {U V} (hu : U.On (marks p)) (hv : V.On (marks q)) :
    s.poly (p ∪ q) (U+V) = s.poly p U * s.poly q V := by
  refine (Pen.pd_cone _).split (Pen.pd_cone _)
    (s.shell _).pins.ink (s.shell _).pins.ink (s.shell _).pins.ink ?_ _ _ hu hv
  intro A B ha hb
  change A.PD _ at ha
  change B.PD _ at hb
  have hab : (A+B).PD (marks (p ∪ q)) := by rw [marks_union]; exact ha.add_union hb
  rw [h.eval hp ha,h.eval hq hb,h.eval (union_sub hp hq) hab,base_union d]
  rw [add_sub_add_comm]
  exact h.mult hp hq d (ok_sub_base.mpr ha) (ok_sub_base.mpr hb)

/-- One-position diagonal normalization. -/
def Diag (s : Sample) (x : Pos) : Prop :=
  ∀ u v : ℝ, s.poly {x} (x.face.diag u v) = u+v

/-- Bright sample. -/
structure Bright (s : Sample) (Ω : Set Pos) : Prop extends Regular s Ω where
  diag {x} : x ∈ Ω → s.Diag x

end Sample

lemma pos_sub {x : Pos} {Ω : Set Pos} (hx : x ∈ Ω) :
    (↑({x} : Finset Pos) : Set Pos) ⊆ Ω := by simp [hx]

lemma pair_sub {x y : Pos} {Ω : Set Pos} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (↑({x,y} : Finset Pos) : Set Pos) ⊆ Ω := by simp [Set.insert_subset_iff,hx,hy]

namespace Pos
variable (x : Pos) {u v : ℚ}

/-- PD diagonal probe. -/
def probe (u v : ℚ) := x.face.diag u v - base {x}

lemma pd_diag (hu : 0 < u) (hv : 0 < v) : (x.face.diag u v).PD (marks {x}) := by
  rw [marks_pos]; exact x.face.pd_diag hu hv

lemma ok_probe (hu : 0 < u) (hv : 0 < v) : Ok {x} (x.probe u v) :=
  ok_sub_base.mpr (x.pd_diag hu hv)

lemma ren_probe (u v) (f) :
    (x.probe u v).ren (axisMap f) = (f x).probe u v := by
  rw [probe,HMat.ren_sub,(x.maps f).ren_diag,ren_base,Finset.image_singleton]; rfl
  simp
end Pos

namespace Sample

variable {p : Finset Pos} {s t : Sample} {Ω Ω' : Set Pos} {x y : Pos}

lemma Bright.probe (h : Bright s Ω) (hx : x ∈ Ω) {u v : ℚ} (hu : 0 < u) (hv : 0 < v) :
    s.v (x.probe u v) = (u : ℝ) + (v : ℝ) :=
  (h.eval (pos_sub hx) (x.pd_diag hu hv)).symm.trans (h.diag hx _ _)

lemma Regular.bright (h : Regular s Ω)
    (e : ∀ x ∈ Ω, ∀ u v : ℚ, 0 < u → 0 < v → s.v (x.probe u v) = (u : ℝ) + (v : ℝ)) :
    Bright s Ω := by
  refine ⟨h,fun {x} hx => x.face.diag_ext (s.shell _) fun u v hu hv => ?_⟩
  exact (h.eval (pos_sub hx) (x.pd_diag hu hv)).trans (e _ hx _ _ hu hv)

/-- Polynomial agreement between regions. -/
structure Matches (s t : Sample) (Ω Ω' : Set Pos) (f : Perm Pos) : Prop where
  maps : Set.MapsTo f Ω Ω'
  src : ∀ x ∈ Ω, (f x).src = x.src
  val {U} : Good Ω U → t.v (U.ren (axisMap f)) = s.v U

lemma Regular.matches_swap (h : Regular s Ω) (w : Sw Ω x y) :
    Matches s s Ω Ω (swap x y) where
  maps := w.shift.mapsTo
  src := w.shift.src
  val := h.sw w

lemma Matches.poly {f : Perm Pos} (m : Matches s t Ω Ω' f)
    (h : Regular s Ω) (k : Regular t Ω') (hp : (↑p : Set Pos) ⊆ Ω) (U) :
    t.poly (p.image f) (U.ren (axisMap f)) = s.poly p U := by
  have hp' : (↑(p.image f) : Set Pos) ⊆ Ω' := by
    rw [Finset.coe_image]
    exact (m.maps.mono_left hp).image_subset
  have c := axisMap_color_on (fun x hx => m.src x (hp hx))
  have i := axisMap_injOn (p:=p) f.injective.injOn
  have a : AxisBij (axisPerm f) (marks p) (marks (p.image f)) := by
    rw [coe_axisPerm,marks_image]
    refine ⟨c,?_⟩
    rw [Finset.coe_image]
    exact i.bijOn_image
  refine ((Pen.pd_cone _).ren_ext (s.shell _).pins (t.shell _).pins a ?_ U).symm
  intro A ha
  change A.PD _ at ha
  have ha' : (A.ren (axisMap f)).PD (marks (p.image f)) := by
    rw [marks_image]; exact ha.ren c i
  rw [coe_axisPerm, h.eval hp ha, k.eval hp' ha',
    ← m.val ((ok_sub_base.mpr ha).good hp), HMat.ren_sub,ren_base f.injective.injOn]

lemma Matches.diag {f : Perm Pos} (m : Matches s t Ω Ω' f)
    (h : Bright s Ω) (k : Regular t Ω') (hx : x ∈ Ω) : t.Diag (f x) := by
  intro u v
  rw [← Finset.image_singleton, ← (x.maps f).ren_diag, m.poly h.toRegular k (pos_sub hx)]
  exact h.diag hx u v

/-- Viewing a sample in larger cloud after reindexing copies. -/
structure View (s t : Sample) (c d : Set ℕ) (σ : Perm ℕ) : Prop where
  maps : Set.MapsTo σ c d
  val {U} : Good (cloud c) U → t.v (U.ren (recopyAxes σ)) = s.v U

variable {c d : Set ℕ} {σ : Perm ℕ}

lemma View.matchesPerm (h : View s t c d σ) :
    Matches s t (cloud c) (cloud d) (recopyPerm σ) :=
  ⟨fun _ hx => h.maps hx,fun _ _ => rfl,h.val⟩

lemma view_trim (s : Sample) (e : c ⊆ d) : View (s.trim (cloud c)) s c d (.refl _) where
  maps := e
  val hu := by
    rw [v_trim,ite_eq_left hu]
    simp [recopyAxes]

lemma view_into_recopy (s : Sample) (h : Set.MapsTo σ c d) :
    View s (s.recopy σ.symm) c d σ where
  maps := h
  val _ := by rw [v_recopy,HMat.ren_ren,recopyAxes_symm_comp,HMat.ren_id]

lemma view_recopied (s : Sample) {w : Set ℕ} (h : Set.MapsTo σ c w) (e : w ⊆ d) :
    View ((s.trim (cloud w)).recopy σ) s c d σ where
  maps := h.mono_right e
  val hu := by rw [v_recopy,v_trim,ite_eq_left (hu.recopy (fun _ hx => h hx))]

end Sample
end OAI.NumberTheory.BSD.RADCOM.SF
