module

public import OAI.NumberTheory.Langlands.AG.Higher.Pages

/-!
# Localization and diagram chasing helpers

Strip lemma on cycle/boundary tapes: given two composable chain maps,
left injective mapping onto kernel of right, and right with acyclic
cokernel (`Loose`), the usual long-exact-sequence arguments.

Polish lemma: Moore normalization on pages, including modulo any
simplicial subobjects. Sweep from slot 0 up; when earlier faces are zero
one clears j-face by subtracting a signed boundary (degeneracy at j).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

namespace Tape

abbrev Line (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]
    (W : ℕ → Type*) [∀ n, AddCommGroup (W n)] [∀ n, Module ℚ (W n)] :=
  ∀ n, V n →ₗ[ℚ] W n

variable {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]
    {W : ℕ → Type*} [∀ n, AddCommGroup (W n)] [∀ n, Module ℚ (W n)]
    {U : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, Module ℚ (U n)]
    (C : Tape V) (D : Tape W) (E : Tape U) (f : Line V W) (g : Line W U)

/-- Cokernel of g acyclic. -/
def Loose : Prop :=
  ∀ (t : ℕ) z, z ∈ E.chain (t+1) → E.d z ∈ (D.chain t).map (g t) →
    ∃ y ∈ D.chain (t+1), z - g _ y ∈ E.b t

structure Strip : Prop where
  c : C.Laws
  d : D.Laws
  e : E.Laws
  left : C.Map D f
  right : D.Map E g
  inj (n) : Function.Injective (f n)
  comp {n x} : x ∈ C.chain n → g _ (f _ x) = 0
  mid {n y} : y ∈ D.chain n → g _ y = 0 → ∃ x ∈ C.chain n, f _ x = y
  loose : D.Loose E g

namespace Strip
variable {C D E f g} (s : C.Strip D E f g) {t : ℕ}
include s

lemma of_cycle {x} (hx : x ∈ C.chain (t+1)) (h : f _ x ∈ D.z t) : x ∈ C.z t :=
  mem_z.mpr ⟨hx,s.inj _ (by rw [← s.left.comm hx,(mem_z.mp h).2,map_zero])⟩

lemma zero {y} (hy : y ∈ D.chain (t+1)) (h : g _ y ∈ E.b t) :
    ∃ x ∈ C.chain (t+1), y - f _ x ∈ D.b t := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨w,hw,e⟩ := s.loose (t+1) z hz ⟨y,hy,h.symm⟩
  have d := (mem_z.mp (s.e.incl e)).2
  rw [map_sub,h,s.right.comm hw,← map_sub] at d
  obtain ⟨x,hx,f⟩ := s.mid ((D.chain _).sub_mem hy (s.d.next hw)) d
  exact ⟨x,hx,w,hw,by rw [f,sub_sub_cancel]⟩

lemma exact_mid {y} (hy : y ∈ D.z t) (h : g _ y ∈ E.b t) :
    ∃ x ∈ C.z t, y - f _ x ∈ D.b t := by
  obtain ⟨x,hx,e⟩ := s.zero hy.1 h
  exact ⟨x,s.of_cycle hx (by simpa using (D.z _).sub_mem hy (s.d.incl e)),e⟩

lemma inj_at {x y} (hy : y ∈ D.chain (t+2)) (e : D.d y = f _ x)
    (h : g _ y ∈ E.b (t+1)) : x ∈ C.b t := by
  obtain ⟨u,hu,b⟩ := s.zero hy h
  have := (mem_z.mp (s.d.incl b)).2
  rw [map_sub,e,s.left.comm hu,sub_eq_zero] at this
  exact ⟨u,hu,s.inj _ this.symm⟩

lemma gy {n x y} (hy : y ∈ D.chain (n+1)) (hx : x ∈ C.chain n) (e : D.d y = f _ x) :
    g _ y ∈ E.z n :=
  mem_z.mpr ⟨s.right.mem hy,by rw [s.right.comm hy,e,s.comp hx]⟩

lemma support (h : E.z t ≤ E.b t) (h' : D.Onto E g (t+1)) :
    C.Equi D f t where
  toMap := s.left
  onto _ hy := s.exact_mid hy (h (s.right.z hy))
  inj hx hb := by
    obtain ⟨y,hy,e⟩ := hb
    obtain ⟨w,hw,p⟩ := h' (s.gy hy hx.1 e)
    exact s.inj_at ((D.chain _).sub_mem hy hw.1)
      (by rw [map_sub,(mem_z.mp hw).2,e,sub_zero]) (by rwa [map_sub])

lemma up {z} (hz : z ∈ E.z t) :
    ∃ y ∈ D.chain (t+1), z - g _ y ∈ E.b t ∧ D.d y ∈ (C.chain t).map (f t) := by
  obtain ⟨y,hy,e⟩ := s.loose t z hz.1 (by rw [(mem_z.mp hz).2]; exact Submodule.zero_mem _)
  have p : g _ y ∈ E.z t := by simpa using (E.z _).sub_mem hz (s.e.incl e)
  exact ⟨y,hy,e,s.mid (s.d.next hy) (by rw [← s.right.comm hy,(mem_z.mp p).2])⟩

lemma high (h : C.chain t = ⊥) : D.Onto E g t := by
  intro z hz
  obtain ⟨y,hy,e,c⟩ := s.up hz
  rw [h,Submodule.map_bot,Submodule.mem_bot] at c
  exact ⟨y,mem_z.mpr ⟨hy,c⟩,e⟩

/-- Alter the lift if the connecting class is zero. -/
lemma adjust {z y x} (hy : y ∈ D.chain (t+2))
    (h : z - g _ y ∈ E.b (t+1)) (e : f _ x = D.d y) (b : x ∈ C.b t) :
    ∃ w ∈ D.z (t+1), z - g _ w ∈ E.b (t+1) := by
  obtain ⟨u,hu,rfl⟩ := b
  refine ⟨_,mem_z.mpr ⟨(D.chain _).sub_mem hy (s.left.mem hu),?_⟩,?_⟩
  · rw [map_sub,s.left.comm hu,e,sub_self]
  · rwa [map_sub,s.comp hu,sub_zero]

variable {V' : ℕ → Type*} [∀ n, AddCommGroup (V' n)] [∀ n, Module ℚ (V' n)]
    {W' : ℕ → Type*} [∀ n, AddCommGroup (W' n)] [∀ n, Module ℚ (W' n)]
    {U' : ℕ → Type*} [∀ n, AddCommGroup (U' n)] [∀ n, Module ℚ (U' n)]
    {C' : Tape V'} {D' : Tape W'} {E' : Tape U'} {f' : Line V' W'} {g' : Line W' U'}
    (s' : C'.Strip D' E' f' g')
    {a : Line V V'} {p : Line W W'} {q : Line U U'}
    (ha : ∀ t, C.Equi C' a t) (hp : D.Map D' p) (hq : ∀ t, E.Equi E' q t)
    (l : ∀ {n x}, x ∈ C.chain n → p _ (f _ x) = f' _ (a _ x))
    (r : ∀ {n y}, y ∈ D.chain n → q _ (g _ y) = g' _ (p _ y))
include s' ha hp hq l r

lemma ontoImage {z y'} (hz : z ∈ E.z t) (hy' : y' ∈ D'.z t)
    (h : g' _ y' - q _ z ∈ E'.b t) :
    ∃ w ∈ D.z t, z - g _ w ∈ E.b t := by
  cases t with
  | zero => exact s.high s.c.bottom hz
  | succ t =>
    obtain ⟨y,hy,e,x,hx,u⟩ := s.up hz
    have hxz := s.of_cycle hx (u.symm ▸ s.d.incl (show D.d y ∈ D.b t from ⟨y,hy,rfl⟩))
    apply s.adjust hy e u
    apply (ha t).inj hxz
    refine s'.inj_at ((D'.chain _).sub_mem (hp.mem hy) hy'.1) ?_ ?_
    · rw [map_sub,hp.comm hy,← u,l hx,(mem_z.mp hy').2,sub_zero]
    · have v := (E'.b _).neg_mem ((E'.b _).add_mem h ((hq 0).toMap.b e))
      rw [map_sub, ← r hy]
      rw [map_sub,sub_add_sub_cancel,neg_sub] at v; exact v

lemma five (t : ℕ) : D.Equi D' p t where
  toMap := hp
  onto y' hy' := by
    obtain ⟨z,hz,e⟩ := (hq t).onto (s'.right.z hy')
    obtain ⟨w,hw,v⟩ := s.ontoImage s' ha hp hq l r hz hy' e
    obtain ⟨x',hx',j⟩ := s'.exact_mid ((D'.z _).sub_mem hy' (hp.z hw))
      (by simpa [map_sub,r hw.1] using (E'.b _).add_mem e ((hq 0).toMap.b v))
    obtain ⟨x,hx,u⟩ := (ha t).onto hx'
    refine ⟨_,(D.z _).add_mem hw (s.left.z hx),?_⟩
    simpa [map_add,map_sub,l hx.1, ← sub_sub] using (D'.b _).add_mem j (s'.left.b u)
  inj {y} hy py := by
    obtain ⟨x,hx,v⟩ := s.exact_mid hy ((hq t).inj (s.right.z hy) (by
      rw [r hy.1]; exact s'.right.b py))
    obtain ⟨k,hk,n⟩ : f' _ (a _ x) ∈ D'.b t := by
      simpa [map_sub,l hx.1] using (D'.b t).sub_mem py (hp.b v)
    obtain ⟨z,hz,e⟩ := (hq _).onto (s'.gy hk ((ha t).toMap.mem hx.1) n)
    obtain ⟨w,hw,u,x₀,hx₀,m⟩ := s.up hz
    have xc := s.of_cycle hx₀ (by rw [m]; exact s.d.incl ⟨w,hw,rfl⟩)
    have r0 : x - x₀ ∈ C.b t := by
      refine (ha t).inj ((C.z _).sub_mem hx xc)
        (s'.inj_at ((D'.chain _).sub_mem hk (hp.mem hw)) ?_ ?_)
      · rw [map_sub,n,hp.comm hw,← m,l hx₀,map_sub,map_sub]
      · simpa [map_sub,r hw] using (E'.b _).add_mem e ((hq 0).toMap.b u)
    have r1 := s.left.b r0
    rw [map_sub,m] at r1
    have r2 := (D.b _).add_mem r1 (show D.d w ∈ D.b t from ⟨w,hw,rfl⟩)
    simpa using (D.b _).add_mem v r2

end Strip
end Tape

open _root_.CategoryTheory Space
open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]
variable {X : Space k} {n : ℕ} {i : ℤ}

abbrev skip (X : Space k) (j : Fin (n+1)) := page X j.succAbove

def Moore (z : block X (n+1)) := ∀ j, skip X j z = 0

structure Polish (X : Space k) where
  null (n : ℕ) : Submodule ℚ (block X n)
  stable {n m : ℕ} {x} : x ∈ null n → ∀ e : Fin m → Fin n, page X e x ∈ null m

namespace Polish
variable (P : Polish X) [Good X]

private lemma tip (j : Fin (n+1))
    {u} (hu : u ∈ chain X i (n+2))
    (l : ∀ q : Fin (n+1), q < j → skip X q.castSucc u ∈ P.null _)
    (g : edge X (skip X j.castSucc u) ∈ P.null _) :
    skip X j (edge X u) - (-1:ℚ)^j.val • skip X j (skip X j.castSucc u) ∈ P.null _ := by
  rw [edge_alt,alt_map,alt,Fin.sum_univ_succAbove _ j.castSucc]
  simp only [skip,Fin.val_castSucc] at g ⊢
  rw [add_sub_cancel_left]
  refine (P.null _).add_mem_iff_left g |>.mp ?_
  rw [edge_alt,alt, ← Finset.sum_add_distrib]
  refine (P.null _).sum_mem (fun q _ => ?_)
  have e : page X (q.predAbove j.castSucc).succAbove (skip X (j.castSucc.succAbove q) u) =
      skip X q (skip X j.castSucc u) := by
    simp only [skip,page_page hu,skip_swap]
  simp only [skip] at e
  rw [← e]
  rcases lt_or_ge q j with h|h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h]
    exact (P.null _).add_mem
      ((P.null _).smul_mem _ (P.stable (l _ h) _))
      ((P.null _).smul_mem _ (P.stable (l _ h) _))
  · rw [Fin.predAbove_castSucc_of_le _ _ h,Fin.succAbove_castSucc_of_le _ _ h]
    simp [pow_succ]

lemma plug (j : Fin (n+1))
    {z} (hz : z ∈ chain X i (n+1))
    (l : ∀ q, q < j → skip X q z ∈ P.null _)
    (g : edge X z ∈ P.null _) :
    ∃ u ∈ chain X i (n+2), ∀ a, a ≤ j → skip X a (z - edge X u) ∈ P.null _ := by
  let r : Fin (n+2) → Fin (n+1) := j.castSucc.insertNth j id
  let w := page X r z
  have we : skip X j.castSucc w = z := by
    rw [skip,show w = page X r z from rfl,page_page hz,
      show r ∘ j.castSucc.succAbove = id from funext fun _ => by simp [r],page_id]
  have wl (q : Fin (n+1)) (h : q < j) : skip X q.castSucc w ∈ P.null _ := by
    have avoid (a : Fin (n+2)) (ha : a ≠ q.castSucc) : q ≠ r a := by
      induction a using j.castSucc.succAboveCases
      · simpa [r] using ne_of_lt h
      · rename_i a
        have : q ≠ a := by
          rintro rfl; exact ha (Fin.succAbove_castSucc_of_lt _ _ h)
        simpa [r]
    choose e he using (fun b => Fin.exists_succAbove_eq (avoid _ (Fin.succAbove_ne _ b)).symm)
    unfold w skip
    rw [page_page hz,← show q.succAbove ∘ e = r ∘ q.castSucc.succAbove from funext he, ← page_page hz]
    exact P.stable (l _ h) _
  refine ⟨(-1:ℚ)^j.val • w, (chain _ _ _).smul_mem _ (page_chain hz _),fun a ha => ?_⟩
  rw [map_sub,map_smul,map_smul]
  have t := P.tip a (show w ∈ _ from page_chain hz _) (fun _ h => wl _ (h.trans_le ha))
  rcases ha.lt_or_eq with h|rfl
  · refine (P.null _).sub_mem (l _ h) ((P.null _).smul_mem _ ?_)
    exact (P.null _).sub_mem_iff_left ((P.null _).smul_mem _
      (P.stable (wl _ h) a.succAbove)) |>.mp (t (by
        rw [edge_alt]; exact alt_mem (fun _ => P.stable (wl _ h) _)))
  · rw [we] at t
    have v := (P.null _).smul_mem ((-1:ℚ)^a.val) (t g)
    rw [smul_sub,← mul_smul, ← mul_pow] at v
    simpa using (P.null _).neg_mem v

lemma clean {z} (hz : z ∈ chain X i (n+1)) (g : edge X z ∈ P.null _) :
    ∃ w ∈ chain X i (n+1), z - w ∈ (script X i).b n ∧ ∀ a, skip X a w ∈ P.null _ := by
  suffices key : ∀ m, m ≤ n+1 → ∃ w ∈ chain X i (n+1),
      z - w ∈ (script X i).b n ∧ ∀ a, a.val < m → skip X a w ∈ P.null _ by
    obtain ⟨w,h,b,t⟩ := key _ le_rfl
    exact ⟨w,h,b,fun a => t a a.isLt⟩
  intro m hm
  induction m with
  | zero => exact ⟨z,hz,by simp, fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨w,h,b,t⟩ := ih (Nat.le_of_succ_le hm)
    have eq : edge X (z-w) = 0 := (Tape.mem_z.mp ((script_laws X i).incl b)).2
    rw [map_sub, sub_eq_zero] at eq
    obtain ⟨u,hu,hu'⟩ := P.plug ⟨m,hm⟩ h t (eq ▸ g)
    refine ⟨_,(chain _ _ _).sub_mem h (edge_chain hu),?_,fun a ha => hu' a (Nat.lt_succ_iff.mp ha)⟩
    rw [show z - (w - edge X u) = edge X u + (z-w) by abel]
    exact ((script X i).b n).add_mem ⟨u,hu,rfl⟩ b

end Polish

lemma moore_clean [Good X] {z} (h : z ∈ (script X i).z n) :
    ∃ w ∈ chain X i (n+1), z - w ∈ (script X i).b n ∧ Moore w := by
  let p : Polish X := ⟨fun _ => ⊥, fun h _ => by rw [Submodule.mem_bot] at h; simp [h]⟩
  obtain ⟨w,hw,b,t⟩ := p.clean (i:=i) h.1 (Tape.mem_z.mp h).2
  exact ⟨w,hw,b,fun j => t j⟩
