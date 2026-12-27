module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rules

/-!
# Avoiding exceptional fibers
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin


namespace Cell

open BSD.Plate Function Filter Topology

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  {M : Stage A} {N : Stage B} {f : A → B} {y : B}


variable {e : B} {η : N.Form}

lemma primitive (hg : ∀ x, N.Good η x) (hd : N.Deg 1 η) (hc : N.d η = 0)
    (he : N.Agree e η 0)
    {s : Set B} (hs : s.Finite) :
    ∃ b, N.Test b ∧ N.Agree e b 0 ∧ ∀ x ∈ s, N.Agree x η (N.d b) := by
  have := N.t2
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, N.test_zero, .refl _, fun _ h => h.elim⟩
  | @insert x s hx hs ih =>
    obtain ⟨b, t, hz, h⟩ := ih
    rcases eq_or_ne x e with rfl|ne
    · refine ⟨b, t, hz, ?_⟩
      rintro y (rfl|hy)
      · exact he.trans (by simpa using hz.symm.d)
      · exact h y hy
    have sc : N.scalar η = 0 := by
      apply N.fn_injective
      rw [← N.part_zero, map_zero]
      exact hd.zero_of_ne (by decide)
    obtain ⟨c, g, r⟩ := (hg x).exists_primitive (by rw [hc]; exact .refl _) (by rw [sc];rfl)
    obtain ⟨a, ta, ea, ha⟩ := (g.sub (t.good x)).exists_test
      ((hs.insert e).isClosed.isOpen_compl.mem_nhds (show x ∉ insert e s by simp [ne, hx]))
    have same (y) (hy : y ∈ insert e s) : N.Agree y (a+b) b := by
      have u := N.notMem_supp.mp (show y ∉ N.supp a from fun h => ha h hy)
      simpa using u.add (.refl b)
    refine ⟨a+b, ta.add t, (same _ (by simp)).trans hz, ?_⟩
    rintro y (rfl|hy)
    · have eq := ea.add (.refl b)
      rw [sub_add_cancel] at eq
      exact r.trans eq.d
    · exact (h y hy).trans (same _ (Set.mem_insert_of_mem _ hy)).symm.d

lemma stokes (o : M.Orientation) {a b : M.Form}
    (ha : ∀ x, M.Good a x) (hd : M.Deg 1 a) (hc : M.d a = 0)
    (hb : M.Test b) : o.integral (a * M.d b) = 0 := by
  have := o.integral_d_mul ha hb.good (hb.good_mul (fun _ _ => ha _)).compact
  simpa [hc, M.odd_of_deg hd] using this.symm

lemma pull_test (hf : M.Smooth N f) (ht : Tendsto f (cocompact A) (𝓝 e))
    (test : N.Test η) (he : N.Agree e η 0) :
    M.Test (M.pull N f η) := by
  have hn := (N.isClosed_supp η).isOpen_compl.mem_nhds (N.notMem_supp.mpr he)
  obtain ⟨t, hc, h⟩ := mem_cocompact.mp (ht hn)
  exact test.pull hf (hc.of_isClosed_subset ((N.isClosed_supp η).preimage hf.continuous)
    (fun _ hx => by_contra fun hnot => h hnot hx))

lemma Gate.integral (G : Gate M N f) (o : M.Orientation) (p : N.Orientation)
    [CompactSpace B] (hf : M.Smooth N f) (ht : Tendsto f (cocompact A) (𝓝 e))
    {α : M.Form} {β : N.Form}
    (αdeg : M.Deg 1 α)
    (βdeg : N.Deg 1 β)
    (ηdeg : N.Deg 1 η)
    (αgood : ∀ x, M.Good α x)
    (βgood : ∀ x, N.Good β x)
    (ηgood : ∀ x, N.Good η x)
    (αclosed : M.d α = 0)
    (βclosed : N.d β = 0)
    (ηclosed : N.d η = 0)
    (ηzero : N.Agree e η 0)
    (hs : G.Sᶜ.Finite)
    (pr : ∀ x, f x ∈ G.S → o.PreservesAt p f x)
    (eq : ∀ y ∈ G.S, G.push α y = β y) :
    o.integral (α * M.pull N f η) = p.integral (β * η) := by
  have := N.t2
  have op := isOpen_compl_iff.mpr hs.isClosed
  rw [compl_compl] at op
  obtain ⟨b, test, z, r⟩ := primitive ηgood ηdeg ηclosed ηzero hs
  have pb := pull_test hf ht test z
  have t := (pull_test hf ht (Stage.test_compact ηgood) ηzero).sub pb.d
  have db := M.d_pull hf (fun x => test.good _)
  rw [db, ← map_sub] at t
  let c := η - N.d b
  have sub : N.supp c ⊆ G.S := by
    intro y hy; by_contra hn
    exact (N.notMem_supp.mpr (by simpa using (r y hn).sub (.refl (N.d b)))) hy
  have push : G.push (α * M.pull N f c) = β * c := by
    rw [G.mul_pull]
    funext y
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases hy : y ∈ N.supp c
    · rw [eq y (sub hy)]
    · rw [N.eq_zero_of_notMem_supp hy, mul_zero, mul_zero]
  have hz := G.integral_push o p (t.good_mul (fun _ _ => αgood _))
    (fun x hx => by
      have h := sub (M.supp_pull N hf.continuous _ (M.supp_mul_right _ _ hx))
      exact ⟨pr x h, op.mem_nhds h⟩)
  rw [push] at hz
  unfold c at hz
  rw [map_sub, ← db, mul_sub, mul_sub, map_sub, map_sub,
    stokes o αgood αdeg αclosed pb,
    stokes p βgood βdeg βclosed test, sub_zero, sub_zero] at hz
  exact hz.symm

end Cell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin
