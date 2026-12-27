module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RipplePane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Courier

/-! # The isogeny jump -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Function CategoryTheory Plate QP Ripple
open scoped Common.Analytic

variable (E : EC ℚ)

local notation "a" => algebraMap ℚ Qbar

abbrev multi (j : ℕ) : E.pond ⟶ E.pond :=
  ⟨GS.NatHom.space (j • 𝟙 (E.block a))⟩

lemma multi_app (j : ℕ) {L} [Field L] (b : Qbar →+* L) (x : (E.block a).pt b) :
    (E.multi j).hom.app b x = j • x :=
  GS.nsmul_app j (𝟙 (E.block a)) b x

variable {j : ℕ}
private lemma list_pre {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (e : Fin (j^2) ≃ ntors V j) (f : V →+ W)
    (sur : Surjective (ntors.map j f))
    (y z : V) (hy : j • y = z) (x : W) :
    j • x = f z ↔ ∃ t, x = f (y + e t) := by
  constructor
  · intro hx
    have hx' : j • (x - f y) = 0 := by
      rw [smul_sub, hx, ← map_nsmul, hy, sub_self]
    obtain ⟨t,ht⟩ := (sur.comp e.surjective) ⟨x-f y,hx'⟩
    refine ⟨t,?_⟩
    rw [map_add]
    exact sub_eq_iff_eq_add'.mp (congrArg Subtype.val ht.symm)
  · rintro ⟨t,rfl⟩
    have he : j • (e t).val = 0 := (e t).property
    rw [← map_nsmul, smul_add, hy, he, add_zero]



variable {I J : Type}

structure Jump (N : Notches E.pond I) (M : Notches E.pond J) (d : Lottery I J j) : Prop where
  center : N.pins none ≫ E.multi j = M.pins none
  reach {L} [Field L] (b : Qbar →+* L) (x : E.pond.space.pt b) (t : J) :
    (E.multi j).hom.app b x = (M.pin t).sign b ↔ ∃ k, x = (N.pin (d (t,k))).sign b

variable [Finite I] [Finite J]

lemma jump [NeZero j] (M : Notches E.pond J) (d : Lottery I J j) :
    ∃ N, E.Jump N M d := by
  have : Finite (ntors E.Dot j) := E.calm.finite_ntors a j
  let e := (Finite.equivFinOfCardEq (n := (j^2)) (E.size j)).symm
  choose y hy using fun i => E.calm.surjective_nsmul a j (E.spot M i)
  let g : Option (J × Fin (j^2)) → E.Dot :=
    fun o => Option.elim o (y none) (fun s => y (some s.1) + (e s.2).val)
  have hg s : j • g s = E.spot M (s.map Prod.fst) := by
    cases s with
    | none => exact hy _
    | some s =>
      have he : j • (e s.2).val = 0 := (e s.2).property
      change j • (_ + (e s.2).val) = _
      rw [smul_add, he, add_zero]
      exact hy _
  have inj : Injective g := by
    intro s t h
    have he := M.distinct _ ((hg s).symm.trans ((congrArg _ h).trans (hg t)))
    rcases s with _|⟨i,k⟩ <;> rcases t with _|⟨u,v⟩ <;> cases he
    · rfl
    · have eq : k = v := e.injective (Subtype.ext (add_left_cancel h))
      rw [eq]
  obtain ⟨f,hf,r⟩ := extra _ (Option.map_injective d.injective) g inj
  let N := E.place f hf
  refine ⟨N,?_,?_⟩
  · apply E.pond.trivialHomEquiv.injective
    change (E.multi j).hom.app (.id Qbar) (((E.place f hf).pins none).sign _) = _
    rw [E.placed,E.multi_app,show f none = g none from r none]
    exact hg none
  · intro L _ b x i
    have z : (M.pin i).sign b = E.calm.map b rfl (E.spot M (some i)) :=
      E.read_nat a _ (b := .id Qbar) b rfl
    rw [E.multi_app,z,list_pre e _ (E.calm.bijective_ntors_map b rfl j).2 _ _ (hy _)]
    refine exists_congr (fun k => ?_)
    change _ ↔ x = E.calm.map b rfl (f (some (d (i,k))))
    rw [show f (some (d (i,k))) = g (some (i,k)) from r (some _)]
    rfl


variable {h : ℕ}

abbrev plan (two : 2 ≤ h) [Nonempty I] (N : Notches E.pond I) :=
  (E.coast two N).profile

namespace Jump
variable {E} {N : Notches E.pond I} {M : Notches E.pond J} {d : Lottery I J j}

abbrev feed (k : E.Jump N M d) : N.gap Set.univ ⟶ M.gap Set.univ :=
  M.lift (N.into _ ≫ E.multi j) (by
    intro _ _ b x i _ e
    obtain ⟨t,eq⟩ := (k.reach b x.val i).mp e
    exact N.apart x _ (Set.mem_univ _) eq)

variable [Nonempty I] [Nonempty J]

def route (k : E.Jump N M d) (two : 2 ≤ h) :
    (E.cove two N).Route (E.cove two M) j :=
  (E.cove two N).route _ k.feed
    (M.gap _ |>.trivialHomEquiv.injective (Subtype.ext
      (congrArg (fun g => Hom.sign g _) k.center)))
    (fun v p => by
      refine (trace_square ((k.feed).pt _).hom ((E.cove two M).view v) ((E.cove two N).view v)
        ((E.multi j).pt _).hom _ (fun _ => rfl) p).trans
        ?_
      exact Pane.stretch E.window j _ (E.multi_app j (pointOf v)) _)

open _root_.Topology Topology Filter

lemma signs (k : E.Jump N M d) [NeZero j] (two : 2 ≤ h) (v) :
    (E.plan two N).Sign (E.plan two M) j (Lottery.pin d)
      ((k.route two).atV v).move := by
  apply Coast.sign_jump
  intro s
  obtain ⟨T⟩ := E.layout
  let z := E.stop N v s
  have inj : Injective (E.stop N v) := fun _ _ e => Option.some.inj (N.distinct _ e)
  have u := E.flash two N v T z (some s)
    (fun _ => inj.eq_iff.trans (by simp))
  have w := E.flash two M v T (j • z) (Lottery.pin d s) (fun t => by
    change j • z = (M.pin t).sign _ ↔ _
    rw [← E.multi_app j (pointOf v) z, k.reach, Lottery.pin_eq]
    exact exists_congr fun _ => inj.eq_iff.trans eq_comm)
  have ht : Tendsto (fun r : ℝ => j * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (j:ℝ))).mul
        (tendsto_id'.mpr (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos (show 0 < (j:ℝ) by exact_mod_cast NeZero.pos j) hx
  obtain ⟨_,⟨p,g⟩,l,m⟩ := ((E.tiny two N v T z).and (u.and (ht.eventually w))).exists
  exact ⟨_,p,l _ g,m _ ((g.map (k.feed.pt _).hom ((E.cove two M).view v) j
    (fun _ => E.multi_app j _ _)).cast _)⟩


end Jump

variable (B : Board meshAlg) (two : 2 ≤ h) [Nonempty I]

def Visit (B : Board meshAlg) (two : 2 ≤ h) (N M : Notches E.pond I) : Prop :=
  ∃ f : Parcel B (E.plan two N) (E.plan two M), f.Signed 1 some

lemma stay (N : Notches E.pond I) : E.Visit B two N N :=
  ⟨.stay ..,fun _ _ => Profile.sign_stay ..⟩

lemma Visit.trans {E : EC ℚ} {B two} {N M L : Notches E.pond I}
    (u : E.Visit B (h:=h) two N M) (w : E.Visit B two M L) : E.Visit B two N L := by
  obtain ⟨f,i⟩ := u
  obtain ⟨g,j⟩ := w
  exact ⟨f.next g,fun v t => Profile.pre _ _ (i v t) (j v t)⟩

def Travels (B : Board meshAlg) (two : 2 ≤ h) : Prop :=
  ∀ {I : Type} [Finite I] [Nonempty I] (N M : Notches E.pond I), E.Visit B two N M

lemma carriedDeck [Nonempty J] (k : E.Travels B two) (N : Notches E.pond I)
    (M : Notches E.pond J) (d : Deck I J h) :
    ∃ f : Parcel B (E.plan two N) (E.plan two M), f.Signed d.scale d.pin := by
  obtain ⟨U,t⟩ := E.jump M d.2
  obtain ⟨f,i⟩ := k N U
  let g : Parcel B (E.plan two U) (E.plan two M) :=
    ⟨fun v _ => ((t.route two).atV v).move,B.hom (t.route two).hom_move⟩
  exact ⟨f.next g,fun _ _ => Profile.pre _ _ (i ..) (t.signs two _)⟩

def fleet (k : E.Travels B two) : Courier B h E.pond.rudder where
  low := by omega
  family {I} _ P := ∃ (_ : Nonempty I), ∃ N, E.plan two N = P
  upstream := by
    rintro J _ Q ⟨_,M,rfl⟩
    let I := Fin (Fintype.card J * (h+1)^2 + 1)
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Option I)
    let N := E.place _ ((Infinite.natEmbedding E.Dot).injective.comp hf)
    refine ⟨I,inferInstance, E.plan two N, ⟨inferInstance,_,rfl⟩,?_,inferInstance,
      E.carriedDeck _ _ k N M⟩
    simp [Deck.Room,I]

omit [Finite I] [Nonempty I] in
lemma spot_ext {N M : Notches E.pond I} (h : E.spot N = E.spot M) : N = M := by
  have e : N.pins = M.pins := funext fun i => E.pond.trivialHomEquiv.injective (congrFun h i)
  cases N; cases M; cases e; rfl

omit [Nonempty I] in
lemma fresh (s : Set E.Dot) (hs : s.Finite) :
    ∃ N : Notches E.pond I, ∀ i, E.spot N i ∉ s := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Option I)
  have := hs.infinite_compl.to_subtype
  let g := Infinite.natEmbedding (sᶜ : Set E.Dot)
  refine ⟨E.place _ (Subtype.val_injective.comp (g.injective.comp hf)), fun i => ?_⟩
  rw [spot, E.placed]
  exact (g (f i)).property

def Step (N M : Notches E.pond I) (r : Option I) : Prop :=
  ∀ i, i ≠ r → E.spot N i = E.spot M i

lemma walks (step : ∀ N M : Notches E.pond I,
    ∀ r, E.Step N M r → E.Visit B two N M) (N M : Notches E.pond I) :
    E.Visit B two N M := by
  classical
  have leg (P Q : Notches E.pond I)
      (ne : ∀ i j, E.spot P i ≠ E.spot Q j) : E.Visit B two P Q := by
    let f (s : Set (Option I)) := s.piecewise (E.spot Q) (E.spot P)
    have hf s : Injective (f s) := by
      intro i j e
      simp only [f,Set.piecewise] at e
      split_ifs at e
      · exact Q.distinct _ e
      · exact (ne j i e.symm).elim
      · exact (ne i j e).elim
      exact P.distinct _ e
    let L s := E.place _ (hf s)
    have x s : E.spot (L s) = f s := funext (E.placed _ _)
    have u s (hs : Set.Finite s) : E.Visit B two P (L s) := by
      induction s,hs using Set.Finite.induction_on with
      | empty =>
        rw [show L ∅ = P from E.spot_ext (by simp [x,f])]
        exact stay ..
      | @insert r s _ _ ih =>
        refine ih.trans (step _ _ r (fun i h => ?_))
        simp [x,f,Set.piecewise,h]
    rw [← show L Set.univ = Q from E.spot_ext (by simp [x,f])]
    exact u _ Set.finite_univ
  obtain ⟨P,k⟩ := E.fresh (I:=I) _ ((Set.finite_range (E.spot N)).union
    (Set.finite_range (E.spot M)))
  exact (leg N P (fun i j e => k j (.inl ⟨i,e⟩))).trans
    (leg P M (fun i j e => k i (.inr ⟨j,e.symm⟩)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
