module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeOps


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars P2 P4

/-! ## Edges & triangles -/

def edge (i j : ℝ) (u : Spoke) : AStar :=
  ⟨{i,j}, i, by simp, fun _ => u⟩

def triangle (i j k : ℝ) (u v : Spoke) : AStar :=
  ⟨{i,j,k}, i, by simp, fun l => if l = k then v else u⟩

variable {i j k : ℝ} {u v : Spoke}

@[simp] theorem edge_face : (edge i j u).face = {i,j} := rfl
@[simp] theorem edge_root : (edge i j u).root = i := rfl
@[simp] theorem edge_wind (l) : (edge i j u).wind l = u := rfl
@[simp] theorem triangle_face : (triangle i j k u v).face = {i,j,k} := rfl
@[simp] theorem triangle_root : (triangle i j k u v).root = i := rfl
@[simp] theorem triangle_wind (l) : (triangle i j k u v).wind l = if l = k then v else u := rfl

@[simp] theorem edge_leaf {l} : (edge i j u).Leaf l ↔ l = j ∧ i ≠ j := by
  simp [Aster.Leaf]; grind

theorem edge_anti (h : u ≤ v) : edge i j v ≤ edge i j u :=
  Aster.le_root Finset.Subset.rfl rfl fun _ _ => h

theorem edge_root_le : Aster.single i ≤ edge i j u :=
  Aster.le_root (by simp [Aster.single]) rfl (by simp [Aster.Leaf,Aster.single])

theorem triangle_left (e : j ≠ k) : edge i j u ≤ triangle i j k u v := by
  refine Aster.le_root (by simp) rfl ?_
  intro l h
  rw [(edge_leaf.mp h).1]; simp [e]

theorem triangle_right : edge i k v ≤ triangle i j k u v := by
  refine Aster.le_root (by simp) rfl ?_
  intro l h
  rw [(edge_leaf.mp h).1]; simp

theorem edge_mem_mask (e : i ≠ j) (b : Box ℝ GQ) : b ∈ (edge i j u).mask ↔
    0 < b.a i ∧ 0 < b.a j ∧ b.a j + Real.exp (b.t i - b.t j) * b.a i <
      u (b.g j * (b.g i)⁻¹) (b.t j - b.t i) := by simp [Aster.mask,e,and_assoc]

theorem edge_reverse_le (e : i ≠ j) :
    edge j i u.transpose ≤ edge i j u := by
  refine ⟨by simp [Finset.subset_iff], ?_⟩
  intro b h
  rw [edge_mem_mask e] at h
  rw [edge_mem_mask e.symm]
  refine ⟨h.2.1,h.1,?_⟩
  have h' := mul_lt_mul_of_pos_left h.2.2 (Real.exp_pos (b.t j - b.t i))
  simpa [mul_add,← mul_assoc,← Real.exp_add,add_comm] using h'

theorem edge_le_reverse (e : i ≠ j) :
    edge i j u ≤ edge j i u.transpose := by
  simpa using edge_reverse_le (u := u.transpose) e.symm

theorem edge_leaf_le (e : i ≠ j) : Aster.single j ≤ edge i j u :=
  edge_root_le.trans (edge_reverse_le e)

/-! ## Monochrome triangles -/

def Covers (u v w : Window) : Prop :=
  ∀ t s, 0 < u t → 0 < v s → v s + Real.exp (t-s) * u t ≤ w (s-t)

section
variable {p q w : Window}

theorem Covers.shift (h : Covers p q w) (x : ℝ) : Covers (p.shift x) (q.shift x) w := by
  intro t s hp hq
  specialize h _ _ hp hq
  simpa using h

theorem Covers.mono {p' q' w' : Window} (h : Covers p q w)
    (hp : p' ≤ p) (hq : q' ≤ q) (hw : w ≤ w') : Covers p' q' w' := by
  intro t s ep eq
  exact le_trans (by gcongr; exact hq _; exact hp _)
    ((h _ _ (ep.trans_le (hp t)) (eq.trans_le (hq s))).trans (hw _))

theorem Covers.of_bounds {T U : ℝ}
    (hp : ∀ t, 0 < p t → |t| ≤ T ∧ p t ≤ U)
    (hq : ∀ t, 0 < q t → |t| ≤ T ∧ q t ≤ U)
    (hw : ∀ t, |t| ≤ 2*T → U + Real.exp (2*T) * U ≤ w t) :
    Covers p q w := by
  intro t s ep eq
  obtain ⟨et,hp⟩ := hp t ep
  obtain ⟨es,hq⟩ := hq s eq
  rw [abs_le] at et es
  refine le_trans ?_ (hw _ (abs_le.mpr ⟨by linarith, by linarith⟩))
  gcongr
  linarith

theorem exists_covers (p q : Window) : ∃ w, Covers p q w := by
  obtain ⟨P,hP⟩ := p.support_bound
  obtain ⟨Q,hQ⟩ := q.support_bound
  obtain ⟨X,hX⟩ := p.upper_bound
  obtain ⟨Y,hY⟩ := q.upper_bound
  let T := max P Q
  let U := max X Y
  obtain ⟨w,hw,_⟩ := Window.exists_dominant (-(2*T)) (2*T) zero_lt_one (U + Real.exp (2*T) * U)
  exact ⟨w,Covers.of_bounds
    (fun _ h => ⟨le_max_of_le_left (hP _ h), le_max_of_le_left (hX _)⟩)
    (fun _ h => ⟨le_max_of_le_right (hQ _ h), le_max_of_le_right (hY _)⟩)
    (fun _ h => hw _ (abs_le.mp h))⟩

theorem Covers.triangle {F : Level} {γ η : F.G} (h : Covers p q w)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    edge j k (Spoke.single F η w) ≤
      triangle i j k (Spoke.single F γ p) (Spoke.single F (η * γ) q) := by
  refine ⟨by simp, ?_⟩
  intro b hb
  obtain ⟨ai,aj,x⟩ := (edge_mem_mask ij _).mp ((triangle_left jk).2 hb)
  obtain ⟨_,ak,y⟩ := (edge_mem_mask ik _).mp (triangle_right.2 hb)
  refine (edge_mem_mask jk _).mpr ⟨aj,ak,?_⟩
  replace x := (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) ai)).trans x
  replace y := (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) ai)).trans y
  obtain ⟨gx,xp⟩ := Spoke.single_support (aj.trans x)
  obtain ⟨gy,yq⟩ := Spoke.single_support (ak.trans y)
  have e : F.res (b.g k * (b.g j)⁻¹) = η := by
    rw [show b.g k * (b.g j)⁻¹ = b.g k * (b.g i)⁻¹ * (b.g j * (b.g i)⁻¹)⁻¹ by group,
      map_mul,map_inv,gx,gy,mul_inv_cancel_right]
  specialize h _ _ xp yq
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
  rw [Spoke.single_eq gx] at x
  rw [Spoke.single_eq gy] at y
  rw [Spoke.single_eq e]
  exact (add_lt_add y (mul_lt_mul_of_pos_left x (Real.exp_pos _))).trans_le h

end

/-! ## Collecting near-zero windows -/

def Near (d : ℝ) (w : Window) : Prop := ∀ t, 0 < w t → |t| ≤ d

variable {d d' : ℝ} {p q w : Window} {F : Level} {γ : F.G}

theorem Near.mono (h : Near d p) (le : d ≤ d') : Near d' p :=
  fun _ hp => (h _ hp).trans le

theorem Near.of_le (h : Near d p) (le : q ≤ p) : Near d q :=
  fun _ hq => h _ (hq.trans_le (le _))

theorem Near.short {ℓ : ℝ} (h : Near d p) (hℓ : 2 * d < ℓ) :
    ShortWind ℓ (Spoke.single F γ p) :=
  Spoke.short_single (a := -d) (b := d) (by linarith)
    fun _ hp => abs_le.mp (h _ hp)

theorem Near.transpose (h : Near d p) : Near d p.transpose := by
  intro t hp
  rw [Window.transpose_apply] at hp
  simpa using h (-t) ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hp)

theorem Near.add (hp : Near d p) (hq : Near d q) : Near d (p + q) := by
  intro t h
  rw [Window.add_apply] at h
  rcases lt_or_ge 0 (p t) with p | p
  · exact hp _ p
  · exact hq _ (by linarith)

theorem exists_near (hd : 0 < d) (F : Level) (M : ℝ) :
    ∃ w : Window, Near d w ∧ ∀ γ : F.G, M < (Spoke.single F γ w).mass := by
  obtain ⟨w,m,h⟩ := Window.exists_mass_large (a := -d) (b := d) (by linarith)
    (M * Nat.card F.G)
  refine ⟨w,fun _ p => (abs_lt.mpr (h _ p)).le, fun _ => ?_⟩
  rw [Spoke.mass_single, lt_div_iff₀ (by rw [Nat.card_eq_fintype_card]; positivity)]
  exact m

theorem exists_near_connector (hd : 0 < d) (hp : Near d p) :
    ∃ w : Window, Near (3 * d) w ∧ p ≤ w ∧ Covers p p w := by
  obtain ⟨U,hU⟩ := p.upper_bound
  have h0 := (p.nonneg 0).trans (hU 0)
  obtain ⟨w,hw,n⟩ := Window.exists_dominant (-(2*d)) (2*d) hd
    (U + Real.exp (2*d) * U)
  refine ⟨w, ?_, ?_, Covers.of_bounds
    (fun _ h => ⟨hp _ h,hU _⟩) (fun _ h => ⟨hp _ h,hU _⟩)
    (fun _ h => hw _ (abs_le.mp h))⟩
  · intro t p
    obtain ⟨_,_⟩ := n _ p
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t
    rcases lt_or_ge 0 (p t) with h | h
    · exact (hU _).trans <| (le_add_of_nonneg_right (by positivity)).trans
        (hw _ <| abs_le.mp <| (hp _ h).trans (by linarith))
    · exact h.trans (w.nonneg _)

/-- A near-zero window `w` contains a supercritical arm, and
allows using that arm twice on a triangle and connecting back via
the same window. Here `M` should bound all bandwidths. -/
def Rich (F : Level) (M : ℝ) (w : Window) : Prop :=
  ∃ p ≤ w, Covers p p w ∧ ∀ γ : F.G, M < (Spoke.single F γ p).mass

theorem Rich.mono {M : ℝ} (h : Rich F M w) (le : w ≤ q) : Rich F M q :=
  let ⟨p,a,b,c⟩ := h
  ⟨p,a.trans le,b.mono le_rfl le_rfl le,c⟩

theorem Rich.mass {M : ℝ} (h : Rich F M w) : M < (Spoke.single F γ w).mass :=
  let ⟨_,a,_,c⟩ := h
  (c γ).trans_le <| Spoke.mass_mono Spoke.valid_single Spoke.valid_single (Spoke.single_mono a)

theorem exists_rich (hd : 0 < d) (F : Level) (M : ℝ) :
    ∃ w, Near d w ∧ Rich F M w := by
  obtain ⟨p,hp,m⟩ := exists_near (by positivity : 0 < d / 3) F M
  obtain ⟨w,n,e,c⟩ := exists_near_connector (by positivity) hp
  exact ⟨w,n.mono (by linarith),p,e,c,m⟩

theorem exists_rich_ge (hd : 0 < d) (F : Level) (M : ℝ) (hp : Near d p) :
    ∃ w, Near d w ∧ Rich F M w ∧ p ≤ w := by
  obtain ⟨w,n,r⟩ := exists_rich hd F M
  exact ⟨w+p,n.add hp,r.mono (le_add_of_nonneg_right p.zero_le),
    le_add_of_nonneg_left w.zero_le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
