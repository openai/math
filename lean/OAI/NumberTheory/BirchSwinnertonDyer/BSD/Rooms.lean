module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ladder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.TensorOps

/-!
Projective space product decomposition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate.M

variable {I : Type*} [Fintype I]
    {A A' : Obj} {B B' : I → Obj}
    {p : ∀ i, M A (B i)} {p' : ∀ i, M A' (B' i)}

def Decomp (p : ∀ i, M A (B i)) : Prop := ∃ q, PB p q

theorem Decomp.transport (h : Decomp p) {u : M A A'} {v : ∀ i, M (B i) (B' i)}
    (hu : u.IsIso) (hv : ∀ i, (v i).IsIso)
    (e : ∀ i, u.Moves (v i) (p i) (p' i)) : Decomp p' := by
  obtain ⟨q,h⟩ := h
  refine ⟨fun i => (v i).inv ≫ᵐ q i ≫ᵐ u,?_,?_,?_⟩
  · intro i
    rw [assoc,assoc,(e i).eq,after (h.diag i),id_comp,(hv i).inv_hom]
  · intro i j hij
    rw [assoc,assoc,(e j).eq,after (h.off hij),zero_comp,comp_zero]
  · apply hu.epi
    rw [comp_sum,comp_id]
    refine Eq.trans ?_ (h.sum_left u)
    exact Finset.sum_congr rfl fun i _ => by rw [(e i).after,(hv i).cancel_hom_inv]

end BSD.Plate.M

namespace BSD.P6.PathMark.Character.Space

open BSD.Plate Dia ProdCat

def coat (n : ℕ) (X : QP ℚ) :
    M (of (Space n ×ᶜ X)) (of (Space n ×ᶜ X)) :=
  (M.of (fst _ _) ≫ᵐ hyper n).mult

def wall (n : ℕ) (X : QP ℚ) (k : ℕ) :
    M (of (Space n ×ᶜ X)) (of X) :=
  (coat n X ^ k) ≫ᵐ M.of (snd _ _)

abbrev walls (n : ℕ) (X : QP ℚ) (k : Fin n) := wall n X k

variable (n : ℕ) (X : QP ℚ)

theorem wall_tensor (k : ℕ) :
    (ofProd _ _).hom.m ≫ᵐ wall n X k =
      (slice n k).against (of X) := by
  induction k with
  | zero =>
    rw [wall,pow_zero,M.one_def,M.id_comp,slice_zero,M.top_against,pr₂_of,Hom.m_post]
    rfl
  | succ k ih =>
    rw [show wall n X (k+1) = coat n X ≫ᵐ wall n X k by
      rw [wall,wall,pow_succ',M.mul_def,M.assoc]]
    rw [coat,M.after₂ (M.ofProd_mult_fst _ _),ih,M.wr_against,M.mult_comp,slice_succ]

theorem decomp : M.Decomp (walls n X) := by
  obtain ⟨q,h⟩ := pb n
  exact M.Decomp.transport ⟨_,h.wr (of X)⟩
    (M.dia_iso (ofProd ..))
    (fun _ => M.dia_iso (Dia.leftUnitor (QP.trivialIsTerminal ℚ) (of X)))
    (fun i => wall_tensor n X i.val)

theorem pure_coat : (coat n X).Pure 2 1 :=
  ((pure_hyper n).pre₀ (M.pure_of _)).mult

theorem pure_wall (i : ℕ) : (wall n X i).Pure (2*i) i := by
  refine (((pure_coat n X).pow i).comp₀ (M.pure_of _)).rez ?_
  ext <;> simp [mul_comm]

theorem rooms :
    ∃ q, M.PB (walls n X) q ∧ ∀ i, (q i).Pure (-(2*i.val)) (-(i.val:ℤ)) :=
  M.pb (walls n X) (fun i => 2*i.val) (fun i => i.val) (fun i => pure_wall n X i.val)
    (decomp n X).choose_spec.pull_bijective


variable {X}
variable {Y : QP ℚ}

theorem wall_natural (u : X ⟶ Y) (i : ℕ) :
    (M.of (pm (𝟙 (Space n)) u)).Moves (M.of u) (wall n X i) (wall n Y i) := by
  have c : (M.of (pm (𝟙 (Space n)) u)).Sync (coat n X) (coat n Y) := by
    rw [M.Sync,M.Moves,coat,coat,M.of_mult,← M.assoc,← M.of_comp,pm_fst,Category.comp_id]
  exact (c.pow i).comp (by rw [M.Moves,← M.of_comp,← M.of_comp,pm_snd])

def spot (h : 0 < n) : QP.trivial ℚ ⟶ Space n := by
  cases n with
  | zero => omega
  | succ n =>
    let zero : QP.trivial ℚ ⟶ QP.affine ℚ (Fin n) :=
      ⟨⟨fun _ _ _ => 0,fun k _ _ => funext fun _ => (map_zero k).symm⟩⟩
    exact zero ≫ (lastChart n).incl

theorem fixed_deg0 (u : Space n ⟶ Space n) {x} (hx : (Space n).BQ.Deg 0 x) :
    u.BQ x = x := by
  by_cases nx : x = 0
  · rw [nx,map_zero]
  obtain ⟨_,h,_⟩ := sparse hx nx
  cases n
  · omega
  obtain ⟨r,rfl⟩ := unit_span hx
  rw [map_rat_smul,QP.Hom.BQ_one]

theorem low_zero {x : M (dia n) M.point} {t : ℤ} (hx : x.Pure (2*t) t)
    (ht : t ≤ 0)
    (h : ∀ v : QP.trivial ℚ ⟶ Space n, M.of ((Space n).toTrivial ≫ v) ≫ᵐ x = 0) :
    x = 0 := by
  refine hx.zero_of_class ?_ (gap n t)
  by_contra nx
  obtain ⟨j,hj,e⟩ := sparse hx.eval_deg nx
  let v := spot n (by omega)
  have k := congrArg M.eval (h v)
  rw [M.eval_zero,M.eval_comp,M.pull_of,fixed_deg0 n _ (hx.eval_deg.cast (by omega))] at k
  exact nx k

/-- Vanishing on both axes suffices in degree 2. -/
theorem axes (m : ℕ) {x : M (of (Space n ×ᶜ Space m)) M.point} (hx : x.Pure 2 1)
    (l : ∀ v : QP.trivial ℚ ⟶ Space n, M.of (pm ((Space n).toTrivial ≫ v) (𝟙 _)) ≫ᵐ x = 0)
    (r : ∀ v : QP.trivial ℚ ⟶ Space m, M.of (pm (𝟙 _) ((Space m).toTrivial ≫ v)) ≫ᵐ x = 0) :
    x = 0 := by
  obtain ⟨q,h,p⟩ := rooms n (Space m)
  have z (i : Fin n) (hi : i.val ≠ 0) : q i ≫ᵐ x = 0 := by
    apply low_zero m (t:=1-i.val)
    · apply ((p i).comp hx).rez
      ext <;> simp <;> omega
    · omega
    · intro v
      let u := (Space m).toTrivial ≫ v
      rw [M.after₂ (h.natural h (M.of (pm (𝟙 _) u)) (fun _ => M.of u)
        (fun j => wall_natural n u j) i).symm,r,M.comp_zero]
  by_cases hn : 0 < n
  · let i : Fin n := ⟨0,hn⟩
    have e : M.of (snd _ _) ≫ᵐ q i ≫ᵐ x = x := by
      have k := h.sum_left x
      rw [Finset.sum_eq_single i] at k
      · simpa [walls,wall,i,M.one_def] using k
      · intro j _ hj
        rw [z j (fun e => hj (Fin.ext e)),M.comp_zero]
      · simp
    apply Eq.trans _ (l (spot n hn))
    nth_rw 2 [← e]
    rw [← M.assoc,← M.of_comp,pm_snd,Category.comp_id,e]
  · exact h.ext (fun i => (hn i.pos).elim)

end BSD.P6.PathMark.Character.Space

end OAI.NumberTheory.BirchSwinnertonDyer
