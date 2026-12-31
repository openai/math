module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Peb

/-!
# Light: lower continuity on kernel intervals

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


open Studio.RR
variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {U V : Submodule E.R A} {F G : ℕ → Submodule E.R A}

private lemma valley {L : Type} [ConditionallyCompleteLattice L] [OrderBot L] [Ranked L] [Valley L]
    {F G : ℕ → L} (f : Antitone F) (g : Antitone G) :
    iInf F ⊔ iInf G = ⨅ n, (F n ⊔ G n) := by
  refine eq_of_le_of_rk_ge (le_ciInf fun n => sup_le_sup (meet_le F n) (meet_le G n)) ?_
  refine le_of_forall_pos_le_add (fun ε t => ?_)
  obtain ⟨_,_,⟨n,rfl,rfl⟩,x,y,u,v⟩ := near_inf_pair (R := fun a b => ∃ n, a = F n ∧ b = G n)
    (f := F) (g := G) (by
      rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
      rcases le_total i j with h|h
      · exact ⟨j,inf_eq_right.mpr (f h),inf_eq_right.mpr (g h)⟩
      · exact ⟨i,inf_eq_left.mpr (f h),inf_eq_left.mpr (g h)⟩)
    (fun i => ⟨i,rfl,rfl⟩) _ (half_pos t)
  rw [rdist_comm,rdist_of_le x] at u
  rw [rdist_comm,rdist_of_le y] at v
  refine (rk_mono (meet_le _ n)).trans ?_
  linarith only [u,v,rk_mono (inf_le_inf x y),rk_sup_add_rk_inf (F n) (G n),
    rk_sup_add_rk_inf (iInf F) (iInf G)]

lemma peb_cont [Clear E A] (f : Antitone F) (g : Antitone G)
    (p : ∀ n, Peb (F n)) (q : ∀ n, Peb (G n)) :
    iInf F ⊔ iInf G = ⨅ n, (F n ⊔ G n) := by
  have h := valley (F := fun n => (p n).obj) (G := fun n => (q n).obj)
    (fun _ _ k => f k) (fun _ _ k => g k)
  have k := congrArg Pebble.sub h
  simp only [Pebble.sub_sup,Pebble.sub_meet] at k
  exact k

/-- Interval of kernels and a finite window W surjecting modulo the floor D. -/
structure Sheet (E : Point) (A : Type) [AddCommGroup A] [Module E.R A] where
  w : Submodule E.R A
  d : Submodule E.R A
  small : Peb w
  floor : Peb (w ⊓ d)

namespace Sheet
variable {s : Sheet E A}

structure Good (s : Sheet E A) (u : Submodule E.R A) : Prop where
  lower : s.d ≤ u
  upper : u ≤ s.w ⊔ s.d
  peb : Peb (s.w ⊓ u)


lemma bot (s : Sheet E A) : s.Good s.d := ⟨le_rfl,le_sup_right,s.floor⟩

lemma top (s : Sheet E A) : s.Good (s.w ⊔ s.d) :=
  ⟨le_sup_right,le_rfl, by simpa using s.small⟩

namespace Good

lemma fill (u : s.Good U) : (s.w ⊓ U) ⊔ s.d = U := by
  rw [inf_comm,inf_sup_assoc_of_le _ u.lower,inf_eq_left.mpr u.upper]

lemma ext_kernel (u : s.Good U) (v : s.Good V) (h : s.w ⊓ U = s.w ⊓ V) : U = V := by
  rw [← u.fill,h,v.fill]

lemma part_sup (u : s.Good U) (v : s.Good V) :
    s.w ⊓ (U ⊔ V) = (s.w ⊓ U) ⊔ (s.w ⊓ V) := by
  conv_lhs => rw [← v.fill,sup_comm _ s.d, ← sup_assoc, sup_eq_left.mpr u.lower]
  exact (inf_sup_assoc_of_le _ inf_le_left).symm

variable [Clear E A]

lemma sup (u : s.Good U) (v : s.Good V) : s.Good (U ⊔ V) :=
  ⟨u.lower.trans le_sup_left, sup_le u.upper v.upper, by rw [u.part_sup v]; exact u.peb.sup v.peb⟩

variable {I : Sort*} {K : I → Submodule E.R A}

lemma all [Nonempty I] (p : ∀ i, s.Good (K i)) : s.Good (iInf K) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨le_iInf fun j => (p j).lower,(iInf_le _ i).trans (p i).upper,?_⟩
  rw [inf_iInf]
  exact Peb.iInf (fun i => (p i).peb)

lemma inf (u : s.Good U) (v : s.Good V) : s.Good (U ⊓ V) :=
  ⟨le_inf u.lower v.lower, inf_le_left.trans u.upper,
    by rw [← inf_inf_inf_comm_sub]; exact u.peb.inf v.peb⟩
where
  inf_inf_inf_comm_sub : (s.w ⊓ U) ⊓ (s.w ⊓ V) = s.w ⊓ (U ⊓ V) := by
    rw [inf_inf_inf_comm,inf_idem]

lemma and_all (u : s.Good U) (p : ∀ i, s.Good (K i)) :
    s.Good (U ⊓ iInf K) := by
  cases isEmpty_or_nonempty I
  · simpa using u
  · exact u.inf (all p)

end Good

lemma cont [Clear E A] (f : Antitone F) (g : Antitone G)
    (p : ∀ n, s.Good (F n)) (q : ∀ n, s.Good (G n)) :
    iInf F ⊔ iInf G = ⨅ n, (F n ⊔ G n) := by
  have u := Good.all p
  have v := Good.all q
  refine (u.sup v).ext_kernel (Good.all fun n => (p n).sup (q n)) ?_
  rw [u.part_sup v,inf_iInf,inf_iInf,inf_iInf]
  simp_rw [fun n => (p n).part_sup (q n)]
  exact peb_cont (fun _ _ k => inf_le_inf le_rfl (f k)) (fun _ _ k => inf_le_inf le_rfl (g k))
    (fun n => (p n).peb) (fun n => (q n).peb)

end Sheet
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
