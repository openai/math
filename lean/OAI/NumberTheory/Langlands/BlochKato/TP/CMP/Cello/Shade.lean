module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Relay
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Ward

/-!
# Local strict transport via cropped plateau windows
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


variable {I J : Finset ℕ} {t : Times} {r : ℕ} {hr : r ∈ I} {w : Windows}
  {E : Point} {X : Sys E.R Area} {D : Deck} {c : Run X D}

lemma Tiny.ward {a b : ℝ} (h : Tiny I r w t a) (ha : 0 ≤ a)
    (le : a+a ≤ b) : (fan hr w).area ≤ ward I t b := by
  refine Fan.area_le.mpr ⟨le_rfl,fun x hx i hi j hj => ?_⟩
  have u := h.lit ha hi (lit_mask hx hi)
  have v := h.lit ha hj (lit_mask hx hj)
  rw [abs_le] at u v ⊢
  constructor <;> linarith

structure Shade where
  radius : ℝ
  pos : 0 < radius

namespace Shade

variable (s : Shade) {x y : ℝ}

open Real

def bump (y x : ℝ) :=
  smoothTransition (2-2*(x-y)/s.radius) * smoothTransition (2+2*(x-y)/s.radius)

lemma nonneg (y x) : 0 ≤ s.bump y x :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

lemma le (y x) : s.bump y x ≤ 1 :=
  (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans (smoothTransition.le_one _)

lemma focus (h : s.bump y x ≠ 0) : |x-y| ≤ s.radius := by
  rw [bump,mul_ne_zero_iff] at h
  have a := mt smoothTransition.zero_of_nonpos h.1
  have b := mt smoothTransition.zero_of_nonpos h.2
  rw [abs_le]
  have hp := s.pos
  field_simp at a b
  constructor <;> linarith

lemma full (h : |x-y| ≤ s.radius/2) : s.bump y x = 1 := by
  rw [abs_le] at h
  have hp := s.pos
  rw [bump,smoothTransition.one_of_one_le,smoothTransition.one_of_one_le,mul_one]
  all_goals field_simp; linarith

def tint (y : ℝ) (v : Win) : Win :=
  v.times (s.bump y) (s.nonneg y) (by unfold bump; fun_prop)

lemma tint_mono (y) : Monotone (s.tint y) :=
  fun _ _ h _ => mul_le_mul_of_nonneg_right (h _) (s.nonneg _ _)

lemma tint_le (y) (v) : s.tint y v ≤ v :=
  fun _ => mul_le_of_le_one_right (v.nonneg _) (s.le _ _)

lemma tint_eq (h : |x-y| ≤ s.radius/2) (v) :
    s.tint y v x = v x := by
  rw [tint,Win.times_apply,s.full h,mul_one]

def crop (r : ℕ) (t : Times) (w : Windows) : Windows :=
  fun i => s.tint (t i - t r) (w i)

lemma thinner : Thinner I r (s.crop r t w) w :=
  fun _ _ => s.tint_le _ _

lemma tiny : Tiny I r (s.crop r t w) t s.radius := by
  intro i _ x h
  rw [crop,tint,Win.times_apply] at h
  exact s.focus (right_ne_zero_of_mul h.ne')

lemma plateau :
    ward I t (s.radius/2) ⊓ (fan hr w).area ≤ (fan hr (s.crop r t w)).area := by
  rintro F ⟨loc,le⟩
  refine ⟨le.1,fun b hb i hi => ?_⟩
  have h := loc.2 _ hb i (Finset.mem_of_mem_erase hi) r hr
  change _ < s.crop _ _ _ i (b.t i - b.t r)
  rw [crop,s.tint_eq h]
  exact le.2 hb i hi

def loom (r : ℕ) (t : Times) (W : Loom) : Loom where
  w i k := s.tint (t i - t r) (W.w i k)
  mono i := (s.tint_mono _).comp (W.mono i)
  cap := W.cap

variable {W : Loom}

lemma ready (g : W.Ready c I r ⊤) :
    (s.loom r t W).Ready c I r ⊤ :=
  ⟨g.face,g.tight.of (s.thinner (t:=t)), fun h => (h rfl).elim,le_top⟩

lemma hot {m : ℝ} {C : Pack D} {e : Dial D} (h : Hot C e t m W)
    (small : m+m ≤ s.radius/2) :
    Hot C e t m (s.loom C.r t W) := by
  refine ⟨h.level,fun i k hk x hx => ?_⟩
  change _ ≤ _ * s.tint (t i - t C.r) _ _
  rw [s.tint_eq (hx.trans small)]
  exact h.high i k hk x hx

end Shade

variable {A C : Pack D} {d e : Dial D} {q : Query A J}

lemma Relay.local_transport (h : Relay C I e d q t) (c : Run X D)
    {U : Area} {x : ambient X I}
    (cover : ∀ k : ℕ → ℕ, C.bill I k ≤ e.budget →
      (fan h.src (C.pin I t k).wind).area ≤ U)
    (hx : x ∈ hush X I t U) :
    rp X h.ij x ∈ hush X J t (fan h.dst q.wind).area := by
  obtain ⟨ε,hε,hush⟩ := mem_hush.mp hx
  let s : Shade := ⟨ε/2,half_pos hε⟩
  obtain ⟨p,mesh,loc,tiny⟩ : ∃ p : Shade, p.radius ≤ D.mesh e.level / 16 ∧
      p.radius ≤ s.radius / 4 ∧ p.radius ≤ D.η :=
    ⟨⟨_,lt_min (div_pos (D.mesh_pos _) (by norm_num))
          (lt_min (div_pos s.pos (by norm_num)) D.η_pos)⟩,
      min_le_left ..,(min_le_right ..).trans (min_le_left ..),
      (min_le_right ..).trans (min_le_right ..)⟩
  refine mem_hush.mpr ⟨_,half_pos p.pos, zeroOn_down p.plateau ?_⟩
  rw [← Scope.ky_top_zero (S:=c.toScope)]
  refine h.strict ⟨p.thinner,p.pos.le,tiny,p.tiny⟩
    (s.hot (Pack.hot mesh) (by linarith))
    (s.ready (Pack.ready h.small h.safe (fun n => (n rfl).elim) le_top))
    .top (fun k _ bill => ?_)
  rw [Scope.ky_top_zero]
  change x ∈ zeroOn X I (fan h.src (s.crop C.r t ((C.loom e t).row k))).area
  exact zeroOn_down (le_inf
    (s.tiny.ward s.pos.le (by simp [s]))
    ((Fan.area_mono (s.thinner.trans (Pack.loom_row k)).fan_le).trans (cover k bill))) hush

lemma Node.closed_hull (p : Node D) : IsClosed p.hull :=
  isClosed_Iic.inter (isClosed_Ici.union
    (isClosed_Ici.inter (show IsClosed { _x : ℝ | p.left ≤ Free.T + 1/2} from
      isClosed_le continuous_const continuous_const)))

lemma Here.hit {ha : A.r ∈ J}
    (h : Here J t (fan ha q.wind).area) : q.Hit t := by
  intro i hi
  rw [Pack.lag_eq]
  refine h.lag (A.leaves_sub J hi) ha
    ((q i).closed_hull.preimage (continuous_id.add continuous_const))
    (fun F hf b hb => ?_)
  exact q.hull (Fan.pos (hf.2 hb) hi)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
