module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Arr
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Engine
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Request
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Two.Final
variable {d : ℕ} {A : CB.Alphabet d}

/-- Reservation sites. -/
structure BandGrid (A : CB.Alphabet d) where
  radius : ℝ
  center : A.Label → Rn d

structure BandGrid.Valid (g : BandGrid A) : Prop where
  pos : 0 < g.radius
  norm : ∀ l, ‖g.center l‖ < g.radius
  ne : ∀ l, g.center l ≠ 0
  dyadic : ∀ l i, IsDyad (g.center l i)
  inj : ∀ l m, A.out l = A.out m → g.center l = g.center m → l = m

def pcSlice (K : Set (Pairs d ℂ)) : Set (PC d) :=
  {z | (fun i => (((pairsPC d).symm z i : ℝ) : ℂ)) ∈ K}

namespace BandGrid

/-- Request and chosen branches realizing all slots and bands. -/
structure Reservation (S : CB.Score A) where
  req : SyncReq d
  thru : S.Tag → SyncBranch d
  leg : A.Label → SyncBranch d

structure Reservation.Valid {S : CB.Score A} (r : Reservation S) (g : BandGrid A) : Prop where
  req : r.req.Valid
  radius : r.req.radius = g.radius
  thru : ∀ i, r.thru i ∈ r.req.thru
  leg : ∀ l, r.leg l ∈ (bif A.out l then r.req.send else r.req.recv)
  thru_dom : ∀ i, (r.thru i).dom = pcSlice (S.slot i).dom
  thru_image : ∀ i, (r.thru i).image = pcSlice (S.slot i).image
  thru_f : ∀ i s z, ((S.slot i).act.arr s).f z = (r.thru i).word.act z.2
  thru_K : ∀ i s z, ((S.slot i).act.arr s).K z = s z.1 * (r.thru i).word.K z.2
  leg_dom : ∀ l, (g.center l, 0) ∈ interior (r.leg l).dom
  leg_act : ∀ l z, (r.leg l).word.act z = z + (S.origin l - g.center l, 0)
  leg_K : ∀ l z, (r.leg l).word.K z = 0

def Reserve : Prop :=
  ∀ {d} {A : CB.Alphabet d} (g : BandGrid A) (S : CB.Score A),
    g.Valid → S.Valid → ∃ r : Reservation S, r.Valid g

end BandGrid
end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.BandGrid

open Two CB
variable {d : ℕ}

/-! ### Real slice by dyadic words -/

/-- A lifted map expressible on the real slice by a dyadic word. -/
def Express (a : Lift d ℂ) : Prop :=
  ∃ b : Lift d ℝ, Lift.Rel Complex.ofRealHom b a ∧
  ∃ w : Word d, w.Dyadic ∧
    (∀ z, w.act (pairsPC d z) = pairsPC d (b.f z)) ∧
    (∀ z, w.K (pairsPC d z) = -(b.cot z))

namespace Express

variable {a b : Lift d ℂ}

theorem one : Express (1 : Lift d ℂ) :=
  ⟨1, .one _, [], Word.dyadic_nil, fun _ => rfl, by simp⟩

theorem mul (ha : Express a) (hb : Express b) : Express (a * b) := by
  obtain ⟨a', ra, u, hu, fu, ku⟩ := ha
  obtain ⟨b', rb, v, hv, fv, kv⟩ := hb
  refine ⟨_, ra.mul rb, v ++ u, hv.append hu, fun z => ?_, fun z => ?_⟩
  · rw [Word.act_append, fv, fu]; rfl
  · rw [Word.K_append, kv, fv, ku, Lift.cot_mul]
    abel

theorem inv (ha : Express a) : Express a⁻¹ := by
  obtain ⟨a', ra, u, hu, fu, ku⟩ := ha
  refine ⟨_, ra.inv, u.rev, hu.rev, fun z => ?_, fun z => ?_⟩
  · obtain ⟨z, rfl⟩ := a'.f.surjective z
    rw [← fu, Word.rev_act_act]
    simp
  · obtain ⟨z, rfl⟩ := a'.f.surjective z
    rw [Lift.cot_inv]
    conv => lhs; rw [← fu, Word.rev_K_act, ku]
    simp

theorem translation (v : Rn d) (hv : ∀ i, Two.IsDyad (v i)) : Express (qtrans v) := by
  let t : Pairs d ℝ := Sum.elim v 0
  have eq : qvec v = Pairs.castVec Complex.ofRealHom t := by
    funext i
    cases i with
    | inl => rfl
    | inr => exact Complex.ofReal_zero.symm
  rw [qtrans, eq]
  refine ⟨_, .translate _ _, Word.translate (v, 0),
    Word.dyadic_translate ⟨hv, fun _ => IsDyad.zero⟩, fun z => ?_, fun z => ?_⟩
  · rw [Word.act_translate, Lift.f_translate, map_add]
    rfl
  · simp [Lift.cot_translate, Pairs.pq_apply, t]

theorem scaling (j : Fin d → ℤ) : Express (diag j) := by
  let u (i) : ℝˣ := Units.mk0 (2 ^ j i) (by positivity)
  let v : Rn d := fun i => (u i : ℝ)
  have ne : ∀ i, v i ≠ 0 := fun i => (u i).ne_zero
  refine ⟨Lift.linear (Sp.scale u), ?_, Word.squeezeAll v, ?_, fun z => ?_, fun z => ?_⟩
  · have e : Sp.map Complex.ofRealHom (Sp.scale u) = Sp.scale (fun i => twoU ^ j i) := by
      rw [Sp.map_scale]
      refine congrArg Sp.scale (funext fun i => Units.ext ?_)
      simp [u, twoU]
    rw [diag, ← e]
    exact .linear _ _
  · refine Word.dyadic_squeezeAll (fun i => IsDyad.two_zpow _) (fun i => ?_)
    simpa [v, u] using IsDyad.two_zpow (-j i)
  · rw [Lift.f_linear, Word.act_squeezeAll ne]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [fst_pairsPC, snd_pairsPC, Sp.scale_apply, Axis.factor, Units.val_inv_eq_inv_val, v]
  · have hpq : Pairs.pq (Sp.scale u z) (Sp.scale u z) = Pairs.pq z z := by
      rw [Pairs.pq_apply, Pairs.pq_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Sp.scale_apply, Axis.factor]
      rw [mul_mul_mul_comm, Units.inv_mul, one_mul]
    rw [Word.K_squeezeAll ne, Lift.cot, Lift.k_linear, Lift.f_linear, hpq]
    simp

theorem turn (i : Fin d) : Express (Lift.linear (Sp.turn i)) := by
  have h := Word.onPair_turn i one_ne_zero
  simp only [inv_one, one_mul] at h
  refine ⟨Lift.linear (Sp.turn i), ?_, Word.turn i 1,
    Word.dyadic_turn i IsDyad.one (by simp), fun z => ?_, fun z => ?_⟩
  · simpa only [Sp.map_turn] using Lift.Rel.linear Complex.ofRealHom (Sp.turn i)
  · rw [Lift.f_linear]
    refine pcPair_ext fun j => ?_
    obtain rfl | hne := eq_or_ne j i
    · rw [h.here]
      simp only [pcPair, fst_pairsPC, snd_pairsPC, Sp.turn_p, Sp.turn_q]
    · rw [h.there hne]
      simp only [pcPair, fst_pairsPC, snd_pairsPC]
      rw [Sp.turn_off _ _ (.inl j) hne, Sp.turn_off _ _ (.inr j) hne]
  · rw [h.lift, Lift.cot, Lift.k_linear, Lift.f_linear, Pairs.pq_apply, Pairs.pq_apply,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [pcPair, fst_pairsPC, snd_pairsPC, Sp.turn_p, Sp.turn_q, Rat.smul_def]
      push_cast
      ring
    · intro j _ hne
      rw [Sp.turn_off _ _ (.inl j) hne, Sp.turn_off _ _ (.inr j) hne, sub_self]

/-- p.q -/
def term (z : PC d) : ℝ := z.2 ⬝ᵥ z.1

theorem shape (s : Shape d) (w : Word d) (hw : w.Dyadic)
    (hf : ∀ z, w.act (pairsPC d z) = pairsPC d z + pairsPC d (s.X z))
    (hk : ∀ z, w.K (pairsPC d z) =
      -(s.contact z + (term (pairsPC d z) - term (w.act (pairsPC d z))) / 2)) :
    Express (s.lift (1 : ℂ)) := by
  have hf' (z) : w.act (pairsPC d z) = pairsPC d ((s.lift 1).f z) := by
    rw [hf, Shape.f_lift, Shape.step, one_smul, map_add]
  refine ⟨s.lift 1, ?_, w, hw, hf', fun z => ?_⟩
  · simpa only [map_one] using Lift.Rel.shape Complex.ofRealHom s 1
  · rw [hk, hf', Lift.cot, Shape.k_lift, one_mul, Rat.smul_def]
    rw [mul_comm, div_eq_mul_inv]
    push_cast
    rw [one_div]
    rfl

theorem pc_left (i : Fin d) :
    pairsPC d (Axis.vec (.inl i)) = -eP i := by
  ext j <;> simp [Axis.vec, Axis.sign, Pi.single_apply, eP]
  split <;> simp

theorem pc_right (i : Fin d) :
    pairsPC d (Axis.vec (.inr i)) = eQ i := by
  ext j <;> simp [Axis.vec, Axis.sign, Pi.single_apply, eQ]

theorem pureQ (i : Fin d) (s : Shape d) (g : Gen d) (a : Pairs d ℝ → ℝ)
    (hX : ∀ z, s.X z = a z • Axis.vec (.inl i))
    (hx : ∀ z, g.X (pairsPC d z) = -(a z • eP i))
    (hk : ∀ z, g.H (pairsPC d z) = s.contact z + a z * z (.inl i) / 2) :
    Express (s.lift (1 : ℂ)) := by
  refine shape _ [(g, 1)] (by simp) (fun z => ?_) (fun z => ?_)
  · rw [Word.act_cons, Word.act_nil, Gen.step, hx, hX, map_smul, pc_left, one_smul, smul_neg]
  · rw [Word.act_cons, Word.act_nil, Word.K_cons, Word.K_nil, Gen.K, hk, Gen.step, hx, one_smul]
    simp [term, eP, ← Pi.single_smul, add_dotProduct]

theorem mix {i j : Fin d} (h : i ≠ j) :
    Express ((Shape.mix (.inr i) (.inr j)).lift (1 : ℂ)) := by
  refine shape _ _ (Word.dyadic_mixPP i j IsDyad.one) (fun z => ?_) (fun z => ?_)
  · rw [Word.act_mixPP, Shape.X, ite_eq_right (by exact h), map_add, map_smul, map_smul,
      pc_right, pc_right]
    apply Prod.ext <;> simp [eQ, ← Pi.single_smul, add_comm]
  · rw [Word.K_mixPP, Word.act_mixPP, Shape.contact]
    simp [term, dotProduct_add]
    ring

theorem of_kickable (h : Kickable a) : Express a := by
  induction h with
  | one => exact one
  | mul _ _ ih ih' => exact mul ih ih'
  | inv _ ih => exact inv ih
  | qtrans v hv => exact translation v hv
  | diag j => exact scaling j
  | turn i => exact turn i
  | square i =>
    refine pureQ i _ (.qs i) (fun z => z (.inl i)) (fun _ => rfl) (fun _ => rfl)
      (fun z => ?_)
    simp only [Gen.H, fst_pairsPC, Shape.contact]
    ring
  | cubic i =>
    refine pureQ i _ (.qc i) (fun z => z (.inl i) ^ 2) (fun _ => rfl) (fun _ => rfl)
      (fun z => ?_)
    simp only [Gen.H, fst_pairsPC, Shape.contact, Rat.smul_def]
    push_cast
    ring
  | mix _ _ h => exact mix h

end Express

/-! ### Through instructions: domain and image -/

def embed : PC d →ₗ[ℝ] Pairs d ℂ where
  toFun z i := (pairsPC d).symm z i
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

theorem embed_closed : Topology.IsClosedEmbedding (embed (d := d)) :=
  LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr fun _ _ e =>
    (pairsPC d).symm.injective (funext fun i => Complex.ofReal_injective (congrFun e i)))

theorem embed_pairs (z : Pairs d ℝ) :
    embed (pairsPC d z) = Pairs.castVec Complex.ofRealHom z := by
  change Pairs.castVec Complex.ofRealHom ((pairsPC d).symm (pairsPC d z)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem slice_disjoint {X Y : Set (Pairs d ℂ)} (h : Disjoint X Y) :
    Disjoint (pcSlice X) (pcSlice Y) :=
  h.preimage embed

structure Through (s : Slot d) (b : SyncBranch d) : Prop where
  valid : b.Valid
  dom : b.dom = pcSlice s.dom
  image : b.image = pcSlice s.image
  act (f z) : (s.act.arr f).f z = b.word.act z.2
  K (f z) : (s.act.arr f).K z = f z.1 * b.word.K z.2

theorem through {s : Slot d} (h : s.Valid) : ∃ b, Through s b := by
  obtain ⟨b, rel, w, hw, act, cost⟩ := Express.of_kickable h.kick
  have comm (z) : embed (w.act z) = s.act.f (embed z) := by
    obtain ⟨z, rfl⟩ := (pairsPC d).surjective z
    rw [act, embed_pairs, embed_pairs, rel.f]
  refine ⟨⟨pcSlice s.dom, w⟩,
    ⟨embed_closed.isCompact_preimage h.compact, h.convex.linear_preimage embed, ?_, hw⟩, rfl,
    ?_, fun f z => ?_, fun f z => ?_⟩
  · obtain ⟨z, hz, hr⟩ := h.real
    let y := fun i => (z i).re
    have eq : embed (pairsPC d y) = z := by
      rw [embed_pairs]
      funext i
      exact Complex.ext rfl (hr i).symm
    exact ⟨_, eq.symm ▸ hz⟩
  · change w.act '' (embed ⁻¹' s.dom) = embed ⁻¹' (s.act.f '' s.dom)
    ext z; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, (comm z).symm⟩
    · rintro ⟨y, hy, e⟩
      have eq : embed (w.rev.act z) = y := s.act.f.injective (by rw [← comm, w.act_rev_act, e])
      exact ⟨_, Set.mem_preimage.mpr (eq.symm ▸ hy), w.act_rev_act z⟩
  · rw [Lift.arr_f, Lift.realPart_eq rel, ← act, LinearIsometryEquiv.apply_symm_apply]
  · rw [Lift.arr_K, Lift.realPart_eq rel, ← mul_neg, ← cost, LinearIsometryEquiv.apply_symm_apply]

/-! ### Legs: translation between grid and port -/

open Filter Metric Topology
variable {A : Alphabet d} (g : BandGrid A) (S : Score A)

def pt (l : A.Label) : PC d := (g.center l, 0)

structure Leg (l : A.Label) (b : SyncBranch d) : Prop where
  valid : b.Valid
  int : g.pt l ∈ interior b.dom
  band : ∀ z ∈ b.dom, ‖z‖ < g.radius ∧ z.1 ≠ 0
  sep : ∀ z ∈ b.dom, ∀ m ≠ l, A.out l = A.out m →
    dist z (g.pt l) < dist z (g.pt m)
  hole : b.image ⊆ pcSlice (S.hole l)
  act (z) : b.word.act z = z + (S.origin l - g.center l, 0)
  K (z) : b.word.K z = 0

theorem leg {g} (hg : Valid g) (l : A.Label) : ∃ b, Leg g S l b := by
  let v : PC d := (S.origin l - g.center l, 0)
  have dv : DyadPoint v :=
    ⟨fun i => (IsDyad.natCast (S.port l i)).sub (hg.dyadic l i), fun _ => IsDyad.zero⟩
  have band : ∀ᶠ z in 𝓝 (g.pt l), ‖z‖ < g.radius ∧ z.1 ≠ 0 := by
    have hn : ‖g.pt l‖ < g.radius := by
      simpa [pt, Prod.norm_def, hg.pos] using hg.norm l
    exact (continuous_norm.continuousAt.eventually (gt_mem_nhds hn)).and
      (continuous_fst.continuousAt.eventually (eventually_ne_nhds (hg.ne l)))
  have sep : ∀ᶠ z in 𝓝 (g.pt l), ∀ m ≠ l, A.out l = A.out m →
      dist z (g.pt l) < dist z (g.pt m) := by
    simp only [eventually_all]
    intro m ne h
    apply (continuousAt_id.dist continuousAt_const).eventually_lt
      (continuousAt_id.dist continuousAt_const)
    simp only [id_eq, dist_self]
    exact dist_pos.mpr (fun e => ne (hg.inj _ _ h (congrArg Prod.fst e)).symm)
  have hole : ∀ᶠ z in 𝓝 (g.pt l), z + v ∈ pcSlice (S.hole l) := by
    have eq : embed (g.pt l + v) = qvec (S.origin l) := by
      simp only [pt, v, Prod.mk_add_mk, add_sub_cancel, add_zero]
      funext i; cases i
      · rfl
      · exact Complex.ofReal_zero
    exact ((embed_closed.continuous.comp (continuous_id.add continuous_const)).continuousAt.eventually
      (show S.hole l ∈ 𝓝 (embed (g.pt l + v)) by rw [eq]; exact closedBall_mem_nhds _ one_pos) :)
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.eventually_iff.mp ((band.and sep).and hole)
  refine ⟨⟨closedBall (g.pt l) r, Word.translate v⟩,
    ⟨isCompact_closedBall .., convex_closedBall .., ⟨_, mem_closedBall_self hr.le⟩,
      Word.dyadic_translate dv⟩,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr),
    fun _ h => (hr' h).1.1, fun _ h => (hr' h).1.2,
    ?_, Word.act_translate v, fun z => (Word.K_translate v z).trans (zero_dotProduct _)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (Word.act_translate v z).symm ▸ (hr' hz).2

theorem family {ι : Type} [Finite ι] (b : ι → SyncBranch d) (s : Set ι)
    (v : ∀ i, (b i).Valid)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (b i).dom (b j).dom ∧ Disjoint (b i).image (b j).image) :
    SyncReq.Family (b '' s) :=
  ⟨(Set.toFinite s).image _, by rintro _ ⟨i, -, rfl⟩; exact v i,
   by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ne
    exact (h i hi j hj (mt (congrArg b) ne)).1,
   by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ne
    exact (h i hi j hj (mt (congrArg b) ne)).2⟩

public theorem reserve : Reserve := by
  intro d A g S hg hS
  choose T hT using fun i => through (hS.slots i)
  choose L hL using leg S hg
  let legs (e : Bool) := L '' {l | A.out l = e}
  have legFamily (e) : SyncReq.Family (legs e) := by
    refine family _ _ (fun l => (hL l).valid) ?_
    intro l hl m hm ne
    have he : A.out l = A.out m := Eq.trans hl (Eq.symm hm)
    exact ⟨Set.disjoint_left.mpr fun _ h h' =>
      ((hL l).sep _ h m ne.symm he).not_gt ((hL m).sep _ h' l ne he.symm),
      (slice_disjoint (hS.holes ne)).mono (hL l).hole (hL m).hole⟩
  let q : SyncReq d := ⟨T '' Set.univ, legs true, legs false, g.radius⟩
  have band (e) : ∀ b ∈ legs e, b.dom ⊆ q.band := by
    rintro _ ⟨l, -, rfl⟩
    exact fun {_} => (hL l).band _
  have hq : q.Valid := by
    refine ⟨hg.pos, family _ _ (fun i => (hT i).valid) ?_,
      legFamily true, legFamily false, ?_, ?_, band true, band false⟩
    · intro i _ j _ ne
      rw [(hT i).dom, (hT j).dom, (hT i).image, (hT j).image]
      exact ⟨slice_disjoint (hS.dom ne), slice_disjoint (hS.image ne)⟩
    · rintro _ ⟨l, hl, rfl⟩ _ ⟨i, -, rfl⟩
      rw [(hT i).dom]
      exact (slice_disjoint (hS.depart l hl i)).mono_left (hL l).hole
    · rintro _ ⟨l, hl, rfl⟩ _ ⟨i, -, rfl⟩
      rw [(hT i).image]
      exact (slice_disjoint (hS.arrive l hl i)).mono_left (hL l).hole
  refine ⟨⟨q, T, L⟩, hq, rfl, fun i => ⟨i, trivial, rfl⟩, ?_,
    fun i => (hT i).dom, fun i => (hT i).image, fun i => (hT i).act, fun i => (hT i).K,
    fun l => (hL l).int, fun l => (hL l).act, fun l => (hL l).K⟩
  intro l
  cases e : A.out l <;> exact ⟨l, e, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.BandGrid
