module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Spool

/-!
Transfer an enlarged pebble diagram across rank twins of a smaller one,
by portraits seen on inverse lens quotients. The iff-comparisons used
below are of *images*, not pullbacks of arbitrary intersections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble

variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  {I : Type} [Preorder I]
  [Clear E A] [Clear E F]

/-- A projection faithful on a common bound computes the term faithfully. -/
theorem Term.send_rk {ι : Type*} (p : Term ι) (f : A →ₗ[E.R] F) (w : ι → Pebble E A)
    {x} (bd : ∀ i ∈ p.vars, w i ≤ x) (inj : Set.InjOn f x.sub) :
    rk (p.eval fun i => send f (w i)) = rk (p.eval w) := by
  have u : p.eval w ≤ x ∧ send f (p.eval w) = p.eval (fun i => send f (w i)) := by
    refine p.related (R := fun a b => a ≤ x ∧ send f a = b) ?_ ?_ (fun i h => ⟨bd i h,rfl⟩)
    · rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
      exact ⟨sup_le l m, send_sup ..⟩
    · rintro _ _ _ _ ⟨l,rfl⟩ ⟨m,rfl⟩
      exact ⟨inf_le_left.trans l, send_inf_inj _ (inj.mono (sub_le.mpr (sup_le l m)))⟩
  rw [← u.2]
  exact (send_rk_eq ..).mpr (inj.mono (sub_le.mpr u.1))

variable {ι κ : Type*}

theorem copy (cd : ∀ i j : I, ∃ k, k ≤ i ∧ k ≤ j)
    (s : Spool I E A) (t : Spool I E F)
    (w : ι → Pebble E A)
    {v : κ → Pebble E A} {v' : κ → Pebble E F}
    (tw : Twin v v')
    (neg : ∀ i, Negative v v' (s.lens i).proj.ker (t.lens i).proj.ker)
    (bd : ∀ p : Term ι, ∃ a, ∀ b ∈ p.vars, w b ≤ w a)
    (seen : ∀ a, ∃ i, Set.InjOn (s.lens i).proj (w a).sub)
    (shot : ∀ i a, ∃ x y, Match v v' x y ∧
      send (s.lens i).proj x = send (s.lens i).proj (w a)) :
    ∃ w' : ι → Pebble E t.Track, Twin w w' ∧
      ∀ a k, w a = v k → w' a = send t.scan (v' k) := by
  choose x y m read using shot
  let u a i := send (s.lens i).proj (w a)
  let z a i := send (t.lens i).proj (y i a)
  have share (i) : Twin (fun a => u a i) (fun a => z a i) := by
    have eq : (fun a => u a i) = _ := (funext (read i)).symm
    rw [eq]
    exact (neg i).twin tw (m i)
  have len (a i) : rk (z a i) = rk (u a i) := (share i (.gen a)).symm
  have onto (a) {i j} (h : i ≤ j) : send (t.edge h) (z a i) = z a j := by
    unfold z Spool.edge
    rw [Lens.send_further]
    have eq : send (s.lens j).proj (x i a) = send (s.lens j).proj (x j a) := by
      rw [read j, ← Lens.send_further (s.mono h), read i, Lens.send_further]
    exact le_antisymm ((neg j).le_iff tw (m i a) (m j a) |>.mp eq.le)
      ((neg j).le_iff tw (m j a) (m i a) |>.mp eq.ge)
  choose atIdx witness using seen
  have inj (a) {j} (h : j ≤ atIdx a) : Set.InjOn (t.edge h) (z a j).sub := by
    rw [← send_rk_eq]
    refine le_antisymm (send_rk_le ..) ?_
    rw [onto a, len, len]
    unfold u
    rw [(send_rk_eq ..).mpr (witness a)]
    exact send_rk_le ..
  choose w' sp img using fun a => t.spool_pebble cd (z a) (onto a) (inj a)
  have le (a b) (h : w a ≤ w b) : w' a ≤ w' b := by
    rw [← sub_le, sp, sp]
    refine t.spool_mono fun i => ?_
    exact ((share i).le_iff (Match.atom a) (Match.atom b)).mp (send_mono _ h)
  have twins : Twin w w' := by
    intro p
    obtain ⟨a,h⟩ := bd p
    let i := atIdx a
    have ii : Set.InjOn (LinearMap.proj i : t.Track →ₗ[E.R] _) (w' a).sub := by
      rw [sp]; exact t.spool_inj cd (z a) (inj a)
    rw [← p.send_rk _ _ h (witness a),
      ← p.send_rk _ _ (fun b hb => le b a (h b hb)) ii,
      show (fun b => send (LinearMap.proj i) (w' b)) = (fun b => z b i) from
        funext (fun b => img b i)]
    exact share i p
  refine ⟨w', twins, fun a k eq => ?_⟩
  have all (i) : send (t.lens i).proj (v' k) = z a i := by
    unfold z
    apply le_antisymm
    · apply ((neg i).le_iff tw (Match.atom k) (m i a)).mp
      rw [read,eq]
    · apply ((neg i).le_iff tw (m i a) (Match.atom k)).mp
      rw [read,eq]
  symm
  apply eq_of_le_of_rk_ge
  · rw [← sub_le, sp]
    rintro _ ⟨r,h,rfl⟩
    exact ⟨fun i => (sub_le.mpr (all i).le) ⟨_,h,rfl⟩,
      fun i j h => t.edge_proj h r⟩
  · have eq' : (t.lens (atIdx a)).proj = (LinearMap.proj (atIdx a)).comp t.scan :=
      LinearMap.ext fun _ => rfl
    have len' : rk (w' a) = rk (z a (atIdx a)) := by
      rw [len]
      unfold u
      rw [(send_rk_eq ..).mpr (witness a)]
      exact (twins (.gen a)).symm
    rw [len', ← all,eq', send_comp]
    exact send_rk_le ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
