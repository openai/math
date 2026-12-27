module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub

/-!
# Chain-condition arguments

Purely algebraic part of noetherian sheaves.
We even prove the Serre property for maps of mixed degrees:
in a stalkwise exact pair, if the outer terms are noetherian
then so is the middle one.
Proof: in the lattice of graded subobjects, call a subobject
`Small` if the interval below it satisfies ACC, `Big` if likewise
above it. By modularity these are stable respectively under
join and meet; the presence of a subobject both small and big
implies noetherianity. For a homogeneous map from a noetherian
object, the image is small; for a homogeneous map to one, the
kernel is big. Decompose our given maps as finite sums of
homogeneous ones. Thus for the incoming map, its image lands
in a small graded subobject. And this subobject is big as well,
because the outgoing map must kill a big graded subobject.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open BSD.Plate CategoryTheory
variable {X Y : Land} {A B C : Box X} {i j k : ℤ}

/-! ## Modular intervals -/

namespace Noeth

variable {L : Type*} [Lattice L] {a b : L}

theorem two_sides [IsModularLattice L]
    (h : WellFoundedGT (Set.Iic a)) (k : WellFoundedGT (Set.Ici a)) :
    WellFoundedGT L :=
  StrictMono.wellFoundedGT (f := fun x =>
    ((⟨x ⊓ a, inf_le_right⟩ : Set.Iic a),
    (⟨x ⊔ a, le_sup_right⟩ : Set.Ici a)))
    (fun _ _ e => strictMono_inf_prod_sup (z := a) e)

theorem smaller (h : WellFoundedGT (Set.Iic a)) (e : b ≤ a) :
    WellFoundedGT (Set.Iic b) :=
  StrictMono.wellFoundedGT (f := fun x => (⟨x.1, x.2.trans e⟩ : Set.Iic a))
    (fun _ _ e => e)

theorem bigger (h : WellFoundedGT (Set.Ici a)) (e : a ≤ b) :
    WellFoundedGT (Set.Ici b) :=
  StrictMono.wellFoundedGT (f := fun x => (⟨x.1, e.trans x.2⟩ : Set.Ici a))
    (fun _ _ e => e)

theorem join_small [IsModularLattice L] (h : WellFoundedGT (Set.Iic a))
    (k : WellFoundedGT (Set.Iic b)) : WellFoundedGT (Set.Iic (a ⊔ b)) := by
  have : WellFoundedGT (Set.Icc b (a ⊔ b)) := by
    have : WellFoundedGT (Set.Icc (a ⊓ b) a) :=
      StrictMono.wellFoundedGT (f := fun x => (⟨x.1,x.2.2⟩ : Set.Iic a)) (fun _ _ e => e)
    exact (infIccOrderIsoIccSup a b).symm.strictMono.wellFoundedGT
  exact StrictMono.wellFoundedGT (f := fun x =>
    ((⟨x.1 ⊓ b, inf_le_right⟩ : Set.Iic b),
     (⟨x.1 ⊔ b, le_sup_right, sup_le x.2 le_sup_right⟩ : Set.Icc b (a ⊔ b))))
    (fun _ _ e => strictMono_inf_prod_sup (z := b) e)

theorem meet_big [IsModularLattice L] (h : WellFoundedGT (Set.Ici a))
    (k : WellFoundedGT (Set.Ici b)) : WellFoundedGT (Set.Ici (a ⊓ b)) := by
  have : WellFoundedGT (Set.Icc (a ⊓ b) a) := by
    have : WellFoundedGT (Set.Icc b (a ⊔ b)) :=
      StrictMono.wellFoundedGT (f := fun x => (⟨x.1,x.2.1⟩ : Set.Ici b)) (fun _ _ e => e)
    exact (infIccOrderIsoIccSup a b).strictMono.wellFoundedGT
  exact StrictMono.wellFoundedGT (f := fun x =>
    ((⟨x.1 ⊓ a, le_inf x.2 inf_le_left, inf_le_right⟩ : Set.Icc (a ⊓ b) a),
     (⟨x.1 ⊔ a, le_sup_right⟩ : Set.Ici a)))
    (fun _ _ e => strictMono_inf_prod_sup (z := a) e)

/-! ## Images of homogeneous maps -/

abbrev Small (S : A.asGraded.Sub) : Prop := WellFoundedGT (Set.Iic S)
abbrev Big (S : A.asGraded.Sub) : Prop := WellFoundedGT (Set.Ici S)

theorem graded (a : Noeth A) : WellFoundedGT A.asGraded.Sub := a

theorem iff : Noeth A ↔ WellFoundedGT A.asGraded.Sub :=
  ⟨graded,fun _ => wellFounded_gt⟩

theorem small_range {u : A.asGraded.raw B.asGraded} (d : u.Closed i)
    (a : Noeth A) : Small d.range := by
  have := a.graded
  apply StrictMono.wellFoundedGT (f := fun S => S.1.comap d)
  intro S T h
  refine lt_of_le_of_ne (Sub.comap_mono _ h.le) (fun e => h.ne ?_)
  replace e := congrArg (Sub.map d) e
  rw [Sub.map_comap,Sub.map_comap,inf_eq_right.mpr S.2,inf_eq_right.mpr T.2] at e
  exact Subtype.ext e

theorem big_ker {u : A.asGraded.raw B.asGraded} (d : u.Closed i)
    (b : Noeth B) : Big d.ker := by
  have := b.graded
  apply StrictMono.wellFoundedGT (f := fun S => S.1.map d)
  intro S T h
  refine lt_of_le_of_ne (Sub.map_mono _ h.le) (fun e => h.ne ?_)
  replace e := congrArg (Sub.comap d) e
  rw [Sub.comap_map,Sub.comap_map,sup_eq_right.mpr S.2,sup_eq_right.mpr T.2] at e
  exact Subtype.ext e

/-- Apply a raw map to the underlying graded boxes. -/
def grade (u : A.raw B) : A.asGraded.raw B.asGraded :=
  raw.ofFits (fun x => u x) (fun x => map_add (u x)) (raw.fits u) u.gl

theorem closed_grade {u : A.raw B} (h : (A.raw B).Deg i u) :
    (grade u).Closed i := by
  have d : (A.asGraded.raw B.asGraded).Deg i (grade u) :=
    raw.deg_iff'.mpr ((raw.deg_iff' (u:=u)).mp h)
  exact ⟨d,(raw.cycle_iff' d).mpr fun x _ => by
    change 0 = tw _ (u x 0)
    rw [map_zero,tw_zero]⟩

/-- Any map from a noetherian object lands in a noetherian
graded subobject. -/
theorem small_cover (a : Noeth A) (u : A.raw B) :
    ∃ S : B.asGraded.Sub, Small S ∧ ∀ x t, u x t ∈ S x := by
  induction u using DG.induction with
  | deg _ u hu => exact ⟨_, small_range (closed_grade hu) a,
      fun x t => ⟨t,rfl⟩⟩
  | add u v ih jh =>
    obtain ⟨S,hs,hu⟩ := ih
    obtain ⟨T,ht,hv⟩ := jh
    exact ⟨_, join_small hs ht, fun x t =>
      DG.Sub.mem_sup.mpr ⟨_,hu x t,_,hv x t,rfl⟩⟩

theorem big_cut (b : Noeth B) (u : A.raw B) :
    ∃ S : A.asGraded.Sub, Big S ∧ ∀ x t, t ∈ S x → u x t = 0 := by
  induction u using DG.induction with
  | deg _ u hu => exact ⟨_, big_ker (closed_grade hu) b, fun _ _ h => h⟩
  | add u v ih jh =>
    obtain ⟨S,hs,hu⟩ := ih
    obtain ⟨T,ht,hv⟩ := jh
    exact ⟨_, meet_big hs ht, fun x t h =>
      show u x t + v x t = 0 by rw [hu x t h.1,hv x t h.2,zero_add]⟩

/-! ## Serre property -/

theorem of_exact (a : Noeth A) (c : Noeth C) {u : A.raw B} {v : B.raw C}
    (e : u.Exact v) : Noeth B := by
  obtain ⟨S,hs,hu⟩ := a.small_cover u
  obtain ⟨T,ht,hv⟩ := c.big_cut v
  have sub : T ≤ S := by
    intro x t h
    obtain ⟨j,rfl⟩ := (e x t).mp (hv x t h)
    exact hu x j
  exact iff.mpr (two_sides hs (bigger ht sub))

theorem of_monic (b : Noeth B) {u : A.raw B} (h : u.Monic) : Noeth A :=
  of_exact b b (u := (0 : B.raw A)) (v := u) fun x t =>
    ⟨fun ht => ⟨0,(map_zero (u x)).trans ht.symm |> h x⟩, by rintro ⟨_,rfl⟩; exact map_zero _⟩

theorem of_epic (a : Noeth A) {u : A.raw B} (h : u.Epic) : Noeth B :=
  of_exact a a (u := u) (v := (0 : B.raw A)) fun x t =>
    ⟨fun _ => h x t,fun _ => rfl⟩

theorem of_bij {u : A.raw B} (h : u.Bij) : Noeth A ↔ Noeth B :=
  ⟨fun a => a.of_epic h.epic,fun b => b.of_monic h.monic⟩

theorem sub (a : Noeth A) (S : A.Sub) : Noeth S.sub := a.of_monic S.monic_ι

theorem quot (a : Noeth A) (S : A.Sub) : Noeth S.quot := a.of_epic S.epic_π

theorem by_sub (S : A.Sub) (s : Noeth S.sub) (t : Noeth S.quot) :
    Noeth A := of_exact s t S.ses.exact

theorem range (a : Noeth A) {u : A.raw B} (d : u.Closed i) :
    Noeth d.range.sub :=
  a.of_epic d.epic_rangeRestrict

theorem smaller_sub {S T : A.Sub} (t : Noeth T.sub) (h : S ≤ T) :
    Noeth S.sub := t.of_monic (Sub.monic_inclusion h)

theorem asGraded (a : Noeth A) : Noeth A.asGraded := a

theorem zero (h : ∀ x (t : A.stalk x), t = 0) : Noeth A := by
  let : Subsingleton A.asGraded.Sub :=
    have s (S T : A.asGraded.Sub) : S ≤ T :=
      fun x t _ => (h x t).symm ▸ (T x).zero_mem
    ⟨fun _ _ => le_antisymm (s _ _) (s _ _)⟩
  exact iff.mpr inferInstance

end Noeth

namespace Sub

variable (S : A.Sub)

/-- Underlying graded subsheaf. -/
@[instance_reducible]
def bare : A.asGraded.Sub where
  fn x := ⟨(S x).toAddSubgroup, fun _ _ => (S x).zero_mem, (S x).part_mem'⟩
  persist' := S.persist'

@[instance_reducible]
def rearm (S : A.asGraded.Sub) (hd : ∀ x t, t ∈ S x → (A.stalk x).d t ∈ S x) :
    A.Sub where
  fn x := ⟨(S x).toAddSubgroup, hd x, (S x).part_mem'⟩
  persist' := S.persist'

theorem bare_le_bare {S T : A.Sub} : S.bare ≤ T.bare ↔ S ≤ T := Iff.rfl

theorem bare_sub : S.bare.sub = S.sub.asGraded := rfl

end Sub

namespace Noeth

theorem small_bare {S : A.Sub} (s : Noeth S.sub) :
    Small S.bare :=
  smaller (small_range (closed_grade S.closed_ι.deg) s)
    (fun _ _ h => ⟨⟨_,h⟩,rfl⟩)

theorem of_small_bare {S : A.Sub} (s : Small S.bare) :
    Noeth S.sub := by
  let d := closed_grade S.closed_ι.deg
  apply iff.mpr
  apply StrictMono.wellFoundedGT (f := fun U =>
    (⟨U.map d, by rintro x _ ⟨t,_,rfl⟩; exact t.2⟩ : Set.Iic S.bare))
  intro U V h
  refine lt_of_le_of_ne (Sub.map_mono _ h.le) (fun e => h.ne ?_)
  have t : U.map d = V.map d := congrArg Subtype.val e
  rw [← Sub.comap_map_of_monic (S:=U) d S.monic_ι,t,Sub.comap_map_of_monic d S.monic_ι]

theorem sup {S T : A.Sub} (s : Noeth S.sub) (t : Noeth T.sub) :
    Noeth (S ⊔ T).sub :=
  of_small_bare (smaller (join_small s.small_bare t.small_bare) (fun x u h => by
    change u ∈ (S ⊔ T) x at h
    rw [Sub.sup_apply,DG.Sub.mem_sup] at h ⊢
    exact h))

theorem sub_bot (A : Box X) : Noeth (⊥ : A.Sub).sub :=
  zero fun _ t => Subtype.ext t.2

theorem finset_sup {I : Type*} {f : I → A.Sub} (t : Finset I)
    (h : ∀ i ∈ t, Noeth (f i).sub) :
    Noeth (t.sup f).sub := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using sub_bot A
  | @insert i t _ ih =>
    rw [Finset.sup_insert]
    exact sup (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

/-! ## Applying ACC -/

theorem wf (a : Noeth A) : WellFoundedGT A.Sub :=
  have := a.graded
  StrictMono.wellFoundedGT (f := Sub.bare) (by
    intro S T h
    exact h)

theorem chain (a : Noeth A) (F : ℕ → A.Sub) (mono : Monotone F) :
    ∃ n, ∀ m, n ≤ m → F n = F m :=
  have := a.wf
  WellFoundedGT.monotone_chain_condition ⟨F,mono⟩

theorem of_chain
    (h : ∀ F : ℕ → A.asGraded.Sub, Monotone F →
      ∃ n, ∀ m, n ≤ m → F n = F m) :
    Noeth A :=
  iff.mpr (wellFoundedGT_iff_monotone_chain_condition.mpr (fun F => h _ F.monotone))

theorem maximal (a : Noeth A) (P : A.Sub → Prop) (h : ∃ S, P S) :
    ∃ S, P S ∧ ∀ T, S ≤ T → P T → T ≤ S := by
  obtain ⟨S,p,m⟩ := a.wf.exists_maximal {S | P S} h
  exact ⟨S,p, fun _ e q => m q e⟩

variable {I : Sort*} [Nonempty I]

private theorem dir_max {L : Type*} [Preorder L] (w : WellFoundedGT L)
    (f : I → L) (h : Directed (· ≤ ·) f) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨_,⟨i,rfl⟩,m⟩ := w.exists_maximal (Set.range f) (Set.range_nonempty _)
  refine ⟨i, fun j => ?_⟩
  obtain ⟨l,p,q⟩ := h i j
  exact q.trans (m ⟨l,rfl⟩ p)

theorem holds (a : Noeth A) (F : I → A.Sub) (h : Directed (· ≤ ·) F) :
    ∃ i, ∀ j, F j ≤ F i :=
  dir_max a.wf F h

theorem holds_range (a : Noeth A) (u : A.raw B)
    (F : I → B.Sub) (h : Directed (· ≤ ·) F) :
    ∃ i, ∀ x t j, u x t ∈ F j x → u x t ∈ F i x := by
  obtain ⟨S,w,m⟩ := a.small_cover u
  obtain ⟨i,hi⟩ := dir_max w (fun i => ⟨S ⊓ (F i).bare,show S ⊓ (F i).bare ≤ S from inf_le_left⟩) (fun i j =>
    have e {i j} (h : F i ≤ F j) := inf_le_inf_left S (Sub.bare_le_bare.mpr h)
    let ⟨l,p,q⟩ := h i j
    ⟨l,e p,e q⟩)
  exact ⟨i,fun x t j h => (hi j x ⟨m x t,h⟩).2⟩

theorem range_one (a : Noeth A) (u : A.raw B)
    (F : I → B.Sub) (h : Directed (· ≤ ·) F)
    (cov : ∀ x t, ∃ i, u x t ∈ F i x) :
    ∃ i, ∀ x t, u x t ∈ F i x := by
  obtain ⟨i,m⟩ := a.holds_range u F h
  exact ⟨i,fun x t => (cov x t).elim (m x t)⟩

theorem le_one {S : A.Sub} (s : Noeth S.sub)
    (F : I → A.Sub) (h : Directed (· ≤ ·) F)
    (cov : ∀ x, ∀ t ∈ S x, ∃ i, t ∈ F i x) :
    ∃ i, S ≤ F i := by
  obtain ⟨i,m⟩ := s.range_one S.ι F h (fun x t => cov x t.val t.2)
  exact ⟨i,fun x t h => m x ⟨t,h⟩⟩

end Noeth

namespace Noeth

/-! ## Finite families -/

variable {I : Type*} [Finite I] {G : I → Box X}

theorem small_bot (A : Box X) : Small (⊥ : A.asGraded.Sub) := by
  unfold Small
  rw [Set.Iic_bot]
  infer_instance

theorem big_top (A : Box X) : Big (⊤ : A.asGraded.Sub) := by
  unfold Big
  rw [Set.Ici_top]
  infer_instance

theorem small_hull (u : ∀ i, (G i).raw A) (h : ∀ i, Noeth (G i)) :
    ∃ S : A.asGraded.Sub, Small S ∧ ∀ i x t, u i x t ∈ S x := by
  classical
  cases nonempty_fintype I
  choose S v m using fun i => (h i).small_cover (u i)
  refine ⟨Finset.univ.sup S,?_,fun i x t =>
    (Finset.le_sup (f := S) (Finset.mem_univ i)) x (m i x t)⟩
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact small_bot _
  | insert i t _ ih => rw [Finset.sup_insert]; exact join_small (v i) ih

theorem big_core (u : ∀ i, A.raw (G i)) (h : ∀ i, Noeth (G i)) :
    ∃ S : A.asGraded.Sub, Big S ∧ ∀ i x t, t ∈ S x → u i x t = 0 := by
  classical
  cases nonempty_fintype I
  choose S v m using fun i => (h i).big_cut (u i)
  refine ⟨Finset.univ.inf S,?_,fun i x t h =>
    m i x t ((Finset.inf_le (f := S) (Finset.mem_univ i)) x h)⟩
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact big_top _
  | insert i t _ ih => rw [Finset.inf_insert]; exact meet_big (v i) ih

theorem of_joint_gen (u : ∀ i, (G i).raw A) (h : ∀ i, Noeth (G i))
    (gen : ∀ x (S : AddSubgroup (A.stalk x)), (∀ i t, u i x t ∈ S) → ∀ t, t ∈ S) :
    Noeth A := by
  obtain ⟨S,v,m⟩ := small_hull u h
  have e : S = ⊤ :=
    top_unique fun x t _ =>
      gen x (S x).toAddSubgroup (fun i => m i x) t
  exact iff.mpr (two_sides v (e ▸ big_top A))

theorem of_joint_sep (u : ∀ i, A.raw (G i)) (h : ∀ i, Noeth (G i))
    (sep : ∀ x t, (∀ i, u i x t = 0) → t = 0) :
    Noeth A := by
  obtain ⟨S,v,m⟩ := big_core u h
  have e : S = ⊥ := bot_unique fun x t ht => sep x t (fun i => m i x t ht)
  exact iff.mpr (two_sides (e ▸ small_bot A) v)

end Noeth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
