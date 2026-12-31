module

public import OAI.NumberTheory.Langlands.AG.Cup.Tally
import OAI.NumberTheory.Langlands.AG.Cup.Atom

/-!
# Completeness of cup induction
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ} {ls : List H.lineR}

lemma port_list_pull {j : Y ⟶ X} (F : Map I H j) (hl : ∀ x ∈ ls, x ∈ port H) :
    ∀ x ∈ ls.map (linePull F), x ∈ port I := by
  intro x h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact port_pull (hl a ha) _

/-- Linear induction on port classes, on a test with generic point. -/
lemma port_induction {P : H.lineR → Prop} {a : H.lineR}
    (hx : Charted X) {x : X.Pt} (hd : Dense ({x} : Set X.Pt)) (ha : a ∈ port H)
    (zero : P 0)
    (step : ∀ y ∈ port H, ∀ z ∈ port H, P y → P z → ∀ u : ℝ, P (y + u • z))
    (stroke : ∀ D : Stroke H, D.cl ∈ port H → Dense D.zerosᶜ → P D.cl) : P a := by
  suffices a ∈ port H ∧ P a from this.2
  have he := port_span H hx x hd ha
  clear ha
  induction he using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨hp,D,rfl,h⟩ := hy
      exact ⟨hp, stroke D hp (hd.mono (Set.singleton_subset_iff.mpr h))⟩
  | zero => exact ⟨(port H).zero_mem, zero⟩
  | add y z _ _ iy iz =>
      refine ⟨(port H).add_mem iy.1 iz.1, ?_⟩
      simpa only [one_smul] using step y iy.1 z iz.1 iy.2 iz.2 1
  | smul u y _ iy =>
      refine ⟨(port H).smul_mem _ iy.1, ?_⟩
      simpa only [zero_add] using step _ (port H).zero_mem y iy.1 zero iy.2 u

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
    [ChartDimAPI k] [ECyAPI k]

private lemma tally_exists (μ : Degree G d) (hf : G.Fresh) (l : ℕ) :
    ∀ ⦃X : Space k⦄ ⦃n : ℤ⦄ ⦃H : GD X⦄ ⦃f : X ⟶ O⦄ ⦃ls : List H.lineR⦄,
      ls.length = l → Ticket G d n H f ls → ∀ z : ECy X n, ∃ r, Tally μ H f ls z r := by
  induction l using Nat.strong_induction_on with | h l ih =>
  suffices h : ∀ ⦃X : Space k⦄ ⦃n : ℤ⦄ ⦃H : GD X⦄ ⦃f : X ⟶ O⦄ ⦃ls : List H.lineR⦄,
      ls.length = l → Ticket G d n H f ls → Whole X n →
      ∀ z : ECy X n, ∃ r, Tally μ H f ls z r by
    intro X n H f ls el t z
    refine Atom.whole_induction (P := fun z => ∃ r, Tally μ H f ls z r)
       t.charted t.dim (t.toStage.fresh hf) z
      ⟨_,.zero t⟩ (fun _ _ ⟨_,a⟩ ⟨_,b⟩ => ⟨_,.add a b⟩) ?_
    intro Y I j hy hyd wy hj F hF w
    have st : Stage H I j := ⟨hy, .of_closedImm hy t.charted hj, _, hF⟩
    have t' : Ticket G d n I (j ≫ f) (ls.map (linePull F)) :=
      ⟨st.comp t.toStage, hyd, by rw [List.length_map, ← t.len], port_list_pull F t.port⟩
    obtain ⟨_,a⟩ := h (by rw [List.length_map,el]) t' wy w
    exact ⟨_,.push t wy hj F hF a⟩
  intro X n H f ls el t w z
  cases ls with
  | nil =>
    have e : n = d := by simpa using t.len
    subst n
    exact ⟨_,.base t w z⟩
  | cons a ls =>
    obtain ⟨x,_,hd⟩ := id w
    have ta := List.forall_mem_cons.mp t.port
    have tt {b} (hb : b ∈ port H) : Ticket G d n H f (b :: ls) :=
      ⟨t.toStage,t.dim,t.len,List.forall_mem_cons.mpr ⟨hb,ta.2⟩⟩
    refine port_induction (P := fun b => ∃ r, Tally μ H f (b :: ls) z r)
      t.charted hd ta.1 ⟨_,.firstZero (tt (port H).zero_mem) _⟩ ?_ ?_
    · rintro b hb c hc ⟨_,tb⟩ ⟨_,tc⟩ u
      exact ⟨_,.first u (tt ((port H).add_mem hb ((port H).smul_mem _ hc))) tb tc⟩
    · intro D hp hu
      have e := t.len
      simp only [List.length_cons] at el e
      have airy := (t.toStage.fresh hf).toAiry
      have slim : Slim D.zeros (n-1) :=
        .of_dense t.charted (by simpa using t.dim) D.closed hu
      let F := redMap H D.zeros
      let j := (X.red D.zeros).ι
      have t' : Ticket G d (n-1) (red H D.zeros) (j ≫ f) (ls.map (linePull F)) :=
        ⟨(stage_red t.charted airy D.closed D.stable).comp t.toStage,
         slim.dim_red t.charted D.closed,
         by rw [List.length_map]; omega, port_list_pull F ta.2⟩
      obtain ⟨_,a⟩ := ih ls.length (by omega) (List.length_map _) t' (ECy.cap (eulerAt D.s j) _ z)
      exact ⟨_,.cut D (tt hp) w (by omega) (t.charted.red_closed D.closed)
        (range_red _) F (cart_red t.charted airy D.closed D.stable) a⟩

/-- Completeness of recursive computations. -/
lemma Degree.Valid.tally [API k] {μ : Degree G d} (h : μ.Valid)
    (t : Ticket G d n H f ls) (z : ECy X n) :
    Tally μ H f ls z (μ.cup.app H f ls z) := by
  obtain ⟨r,a⟩ := tally_exists μ h.fresh _ rfl t z
  rw [a.cup_eq h]
  exact a

end Cup
end OAI.NumberTheory.Langlands.AG
