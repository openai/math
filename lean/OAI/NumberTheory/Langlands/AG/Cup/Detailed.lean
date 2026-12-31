module

public import OAI.NumberTheory.Langlands.AG.Cup.TallyBuild
import OAI.NumberTheory.Langlands.AG.Cup.Atom

/-!
# Local positivity and vanishing

Supplementary law of intersection numbers. Also a vanishing theorem if a list
of sections has empty intersection.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ} {ls : List H.lineR}

private def Frax (H : GD X) (x : H.lineR) (s : Set X.Pt) : Prop :=
  ∃ D : Stroke H, D.zeros ⊆ s ∧ ∃ r : ℝ, x = r • D.cl

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] in
private lemma Frax.pull {x : H.lineR} {s : Set X.Pt} (hx : Frax H x s)
    {j : Y ⟶ X} (F : Map I H j) :
    Frax I (linePull F x) (ptMap j ⁻¹' s) := by
  obtain ⟨D,h,r,rfl⟩ := hx
  exact ⟨_, (D.zeros_pull F).le.trans (Set.preimage_mono h), r, by rw [D.cl_pull,map_smul]⟩

variable [ChartDimAPI k] [ECyAPI k] [API k]
variable {μ : Degree G d}
universe u

private lemma vanish_aux {α : Type u} (h : μ.Valid) (l : ℕ) :
    ∀ {X : Space k} {n : ℤ} {H : GD X} {f : X ⟶ O} (L : α → H.lineR) (s : α → Set X.Pt)
      (xs : List α) (ls : List H.lineR), xs.length = l → Ticket G d n H f (xs.map L ++ ls) →
      (∀ a ∈ xs, Frax H (L a) (s a)) → (∀ p : X.Pt, ∃ a ∈ xs, p ∉ s a) →
      ∀ z : ECy X n, μ.cup.app H f (xs.map L ++ ls) z = 0 := by
  induction l using Nat.strong_induction_on with | h l ih =>
  suffices whole : ∀ {X : Space k} {n : ℤ} {H : GD X} {f : X ⟶ O}
      (L : α → H.lineR) (s : α → Set X.Pt)
      (xs : List α) (ls : List H.lineR), xs.length = l → Ticket G d n H f (xs.map L ++ ls) →
      Whole X n → (∀ a ∈ xs, Frax H (L a) (s a)) → (∀ p : X.Pt, ∃ a ∈ xs, p ∉ s a) →
      ∀ z : ECy X n, μ.cup.app H f (xs.map L ++ ls) z = 0 by
    intro X n H f L s xs ls len t hD hs z
    refine Atom.whole_induction (P := fun z => μ.cup.app H f (xs.map L ++ ls) z = 0)
      t.charted t.dim (t.toStage.fresh h.fresh) z
      (map_zero _) (fun _ _ a b => by rw [map_add,a,b,add_zero]) ?_
    intro Y I j hy hyd wy hj F hF w
    have st : Stage H I j := ⟨hy, .of_closedImm hy t.charted hj, _, hF⟩
    have t' : Ticket G d n I (j ≫ f) ((xs.map L ++ ls).map (linePull F)) :=
      ⟨st.comp t.toStage, hyd, by rw [List.length_map, ← t.len], port_list_pull F t.port⟩
    rw [h.laws.push t.toStage t.dim hy hyd st.proper F hF t.port]
    rw [List.map_append,List.map_map] at t' ⊢
    exact whole _ (fun a => ptMap j ⁻¹' s a) _ _ len t' wy (fun a ha => (hD a ha).pull F)
      (fun p => hs (ptMap j p)) w
  intro X n H f L s xs ls len t whole hD hs z
  obtain ⟨p,_,hp⟩ := whole
  obtain ⟨a,ha,has⟩ := hs p
  classical
  let ys := xs.erase a
  have pe : xs.Perm (a :: ys) := List.perm_cons_erase ha
  have yl := pe.length_eq
  rw [List.length_cons,len] at yl
  have pm : List.Perm (xs.map L ++ ls) (L a :: (ys.map L ++ ls)) :=
    (pe.map _).append_right _
  have tp := List.forall_mem_cons.mp (fun b hb => t.port b (pm.mem_iff.mpr hb))
  rw [μ.cup.perm _ pm]
  obtain ⟨D,hsub,r,e⟩ := hD a ha
  rw [e, μ.cup.smul]
  by_cases hr : r = 0
  · simp [hr]
  have hpD : D.cl ∈ port H := by
    rw [← inv_smul_smul₀ hr D.cl, ← e]
    exact (port H).smul_mem _ tp.1
  have airy := (t.toStage.fresh h.fresh).toAiry
  let j := (X.red D.zeros).ι
  let F := redMap H D.zeros
  have hu : Dense D.zerosᶜ := hp.mono (Set.singleton_subset_iff.mpr (mt (@hsub p) has))
  have slim : Slim D.zeros (n-1) :=
    .of_dense t.charted (by simpa using t.dim) D.closed hu
  have t' : Ticket G d (n-1) (red H D.zeros) (j ≫ f) ((ys.map L ++ ls).map (linePull F)) :=
    ⟨(stage_red t.charted airy D.closed D.stable).comp t.toStage,
     slim.dim_red t.charted D.closed,
     by
       have en := t.len; rw [pm.length_eq,List.length_cons] at en
       rw [List.length_map]; omega, port_list_pull F tp.2⟩
  rw [h.laws.cut t.toStage t.dim t'.charted t'.dim (by omega) (t.charted.red_closed D.closed) F
    (cart_red t.charted airy D.closed D.stable) D (range_red _).ge hpD tp.2]
  rw [List.map_append,List.map_map] at t' ⊢
  rw [ih ys.length (by omega) _ (fun a => ptMap j ⁻¹' s a) _ _ rfl t' ?_ ?_, smul_zero]
  · intro b hb
    exact (hD b (pe.mem_iff.mpr (List.mem_cons_of_mem _ hb))).pull F
  · intro q
    obtain ⟨b,hb,hn⟩ := hs (ptMap j q)
    rcases List.mem_cons.mp (pe.mem_iff.mp hb) with rfl | hb
    · exact (hn (hsub ((range_red _).le (Set.mem_range_self q)))).elim
    · exact ⟨b,hb,hn⟩

/-- Vanishing if a list of sections has empty intersection. The corresponding
line classes can be multiplied by arbitrary real coefficients. -/
lemma Degree.Valid.vanish {α : Type u} {xs : List α} {l : α → H.lineR}
    {s : α → Set X.Pt} (h : μ.Valid)
    (t : Ticket G d n H f (xs.map l ++ ls))
    (hD : ∀ a ∈ xs, ∃ D : Stroke H, D.zeros ⊆ s a ∧ ∃ r : ℝ, l a = r • D.cl)
    (hs : ∀ p : X.Pt, ∃ a ∈ xs, p ∉ s a) (z : ECy X n) :
    μ.cup.app H f (xs.map l ++ ls) z = 0 :=
  vanish_aux h _ _ s _ _ rfl t hD hs z

/-- Supplementary interface: positivity if the first class is only
weak at generic points (of top dimension). -/
class Detailed (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] :
    Prop where
  first_pos {O X : Space k} {G : GD O} {H : GD X} {f : X ⟶ O} {d n : ℤ}
    {μ : Degree G d} {x : H.lineR} {ls : List H.lineR}
    (h : μ.Valid) (t : Ticket G d n H f (x :: ls))
    (hx : ∀ p : X.Pt, HasDim p n → x ∈ H.weakAt p) (hl : ∀ y ∈ ls, y ∈ H.weak)
    {z : ECy X n} (hz : z.Effective) : 0 ≤ μ.cup.app H f (x :: ls) z

alias Degree.Valid.first_pos := Detailed.first_pos

end Cup
end OAI.NumberTheory.Langlands.AG
