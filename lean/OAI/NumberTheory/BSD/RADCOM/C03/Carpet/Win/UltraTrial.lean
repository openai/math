module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Ultra

/-!
# Passing trial conditions to an ultralimit

Split degree equality passes by taking a recovery on the block
and separating it into its two pieces. Movement differences
pass on *any* representatives of a regular limit cut, by Lipschitz
control and compatibility of movement with recovery. This lets us
pass the mixed strip twist equality even though the strip of
recovering endpoints needn't itself be a recovery.

Finally apply this ultralimit argument to simultaneous lower bounds
on scores, giving `Closedness`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Win

open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {S : Studio} {P : Carpet S} {σ : Setup P} {s : Sequence σ}
namespace Cone
variable (L : Cone s) {A B C : S.Obj}

abbrev Rec (xs : s.Cuts A) (x : L.Q.Cut A) :=
  Deg.Recover s.U L.R (fun i => (s.q i).D A) (L.Q.D A) xs x

lemma split {u : S.Hom A C} {v : S.Hom B C} {p q}
    (d : S.Double u v p q) (hs : ∀ i, (s.q i).Split u v) :
    L.Q.Split u v := by
  have lower {x y} (hx : L.Q.Reg x) (hy : L.Q.Reg y) :
      L.Q.Reg (L.Q.block u v x y) ∧ L.Q.deg x + L.Q.deg y ≤ L.Q.deg (L.Q.block u v x y) := by
    obtain ⟨_, h⟩ := (L.relaxed A).upper hx
    obtain ⟨_, g⟩ := (L.relaxed B).upper hy
    exact (L.relaxed C).lower_bound (h.rep.block g.rep u v)
      ((h.ev.and g.ev).mono fun i hi => ((hs i).reg ..).mpr hi)
      (h.lim.add g.lim)
      ((h.ev.and g.ev).mono fun i hi => ((hs i).deg hi.1 hi.2).ge)
  have upper {x y} (hz : L.Q.Reg (L.Q.block u v x y)) :
      L.Q.Reg x ∧ L.Q.Reg y ∧ L.Q.deg (L.Q.block u v x y) ≤ L.Q.deg x + L.Q.deg y := by
    obtain ⟨_, h⟩ := (L.relaxed C).upper hz
    have ev := h.ev.mono fun i hi => (s.q i).separate d (hs i) hi
    have hx := h.rep.comap u
    have hy := h.rep.map q
    rw [L.Q.comap_left_block d] at hx
    rw [L.Q.map_block_snd d] at hy
    obtain ⟨rx, ry, le, _⟩ := (L.relaxed A).lower_two (L.relaxed B)
      hx hy (ev.mono fun _ => And.left) (ev.mono fun _ hi => hi.2.1)
      h.lim (ev.mono fun _ hi => hi.2.2)
    exact ⟨rx, ry, le⟩
  exact {
    reg := fun _ _ => ⟨fun hz => ⟨(upper hz).1, (upper hz).2.1⟩,
      fun h => (lower h.1 h.2).1⟩
    deg := fun hx hy => le_antisymm (upper (lower hx hy).1).2.2 (lower hx hy).2
  }

section Movement

variable {f : S.Hom A B} {k : ℝ}
variable (hf : S.IsIso f) (hm : ∀ i, (s.q i).Move f k)
include hf hm

lemma move_cross {xs x} (hx : L.Rec xs x) {y} (hy : L.Q.Reg (L.Q.map f y)) :
    L.Q.Reg (L.Q.map f x) ∧ L.Q.Reg y ∧
      (y = x → L.Rec (fun i => (s.q i).map f (xs i)) (L.Q.map f x)) := by
  obtain ⟨zs, hz⟩ := (L.relaxed B).upper hy
  have ry := hz.rep.map hf.inv
  rw [L.Q.map_inv_map] at ry
  have ev : ∀ᶠ i in s.U, (s.q i).Reg ((s.q i).map hf.inv (zs i)) :=
    hz.ev.mono fun i hi => ((hm i).reg _).mp (by rw [(s.q i).map_map_inv]; exact hi)
  have H := (L.relaxed B).lower_two (L.relaxed A)
    (hx.rep.map f) ry (hx.ev.mono fun i hi => ((hm i).reg _).mpr hi) ev
    ((hx.lim.add hz.lim).sub ((hx.rep.distance ry).const_mul k))
    ((hx.ev.and ev).mono fun i hi => by
      have h := (abs_le.mp ((hm i).lip hi.1 hi.2)).1
      rw [(s.q i).map_map_inv] at h
      linarith only [h])
  refine ⟨H.1, H.2.1, fun he => (H.2.2.2 ?_).1⟩
  rw [he, dist_self, mul_zero, sub_zero, add_comm]

lemma move_reg (x) : L.Q.Reg (L.Q.map f x) ↔ L.Q.Reg x := by
  constructor
  · intro h
    obtain ⟨_, hb⟩ := (L.relaxed A).upper (L.Q.reg_bot A)
    exact (L.move_cross hf hm hb h).2.1
  · intro h
    obtain ⟨_, hx⟩ := (L.relaxed A).upper h
    exact (L.move_cross hf hm hx (y := ⊥) (by rw [L.Q.map_bot]; exact L.Q.reg_bot B)).1

lemma move_rec {xs x} (hx : L.Rec xs x) :
    L.Rec (fun i => (s.q i).map f (xs i)) (L.Q.map f x) :=
  (L.move_cross hf hm hx ((L.move_reg hf hm x).mpr hx.reg)).2.2 rfl

lemma move : L.Q.Move f k where
  reg := L.move_reg hf hm
  lip hx hy := by
    obtain ⟨_, hx⟩ := (L.relaxed A).upper hx
    obtain ⟨_, hy⟩ := (L.relaxed A).upper hy
    exact le_of_tendsto_of_tendsto
      ((((L.move_rec hf hm hx).lim.sub hx.lim).sub
        ((L.move_rec hf hm hy).lim.sub hy.lim)).abs)
      ((hx.rep.distance hy.rep).const_mul k)
      ((hx.ev.and hy.ev).mono fun i hi => (hm i).lip hi.1 hi.2)

lemma move_difference {xs} {x : L.Q.Cut A} (hx : L.Q.Reg x)
    (rx : L.R xs x) (ev : ∀ᶠ i in s.U, (s.q i).Reg (xs i)) :
    Tendsto (fun i => (s.q i).deg ((s.q i).map f (xs i)) - (s.q i).deg (xs i))
      s.U (𝓝 (L.Q.deg (L.Q.map f x) - L.Q.deg x)) := by
  obtain ⟨_, hx⟩ := (L.relaxed A).upper hx
  refine ((L.move_rec hf hm hx).lim.sub hx.lim).congr_dist ?_
  have ht := (hx.rep.distance rx).const_mul k
  rw [dist_self, mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hx.ev, ev] with i h₁ h₂
  rw [Real.dist_eq]
  exact (hm i).lip h₁ h₂

end Movement

lemma sym : L.Q.Sym where
  split_ctx H A B := L.split ((S.double A B).whisker H)
    fun i => (s.b i).sym.split_ctx H A B
  braid_ctx H A B := L.move ((S.braid_iso A B).whisker H)
    fun i => (s.b i).sym.braid_ctx H A B

lemma glide {f : S.Hom A B} {k} (g : P.Glide f k) : L.Q.Glide f k where
  iso := g.iso
  nonneg := g.nonneg
  move_whisker H := L.move (g.iso.whisker H) fun i => ((s.b i).glide g).move_whisker H

section Mixed

variable {x x' : L.Q.Cut A} {y : P.Cut B}
variable (hx : L.Q.Reg x) (hx' : L.Q.Reg x') (h : x ≤ x') (hy : P.Reg y)
include hx hx' h hy

lemma mixed :
    L.Q.Reg (L.Q.strip x x' (L.e.cut y)) ∧
    L.Q.deg x * P.rk B + len x * P.total B +
      (L.Q.deg x' - L.Q.deg x) * len y + (len x' - len x) * P.deg y ≤
    L.Q.deg (L.Q.strip x x' (L.e.cut y)) := by
  obtain ⟨_, _, rx, rx', le⟩ := L.recover_pair hx hx' h
  exact (L.relaxed _).lower_bound
    (rx.rep.strip rx'.rep (L.r_e y))
    ((rx.ev.and rx'.ev).mono fun i hi => (s.b i).reg_strip hi.1 hi.2 (le i) hy)
    ((((rx.lim.mul_const _).add (rx.rep.length.mul_const _)).add
      ((rx'.lim.sub rx.lim).mul_const _)).add
      ((rx'.rep.length.sub rx.rep.length).mul_const _))
    ((rx.ev.and rx'.ev).mono fun i hi => (s.b i).bound_strip hi.1 hi.2 (le i) hy)

lemma twist {f : S.Hom B C} {k} (g : P.Glide f k) :
    L.Q.deg (L.Q.strip x x' (L.e.cut (P.map f y))) -
      L.Q.deg (L.Q.strip x x' (L.e.cut y)) =
    len x * (P.total C - P.total B) +
      (len x' - len x) * (P.deg (P.map f y) - P.deg y) := by
  obtain ⟨_, _, rx, rx', le⟩ := L.recover_pair hx hx' h
  have ht := L.move_difference (g.iso.whisker A)
    (fun i => ((s.b i).glide g).move_whisker A)
    (L.mixed hx hx' h hy).1
    (rx.rep.strip rx'.rep (L.r_e y))
    ((rx.ev.and rx'.ev).mono fun i hi => (s.b i).reg_strip hi.1 hi.2 (le i) hy)
  rw [L.e.map, ← L.Q.map_whisker_strip g.iso]
  refine tendsto_nhds_unique_of_eventuallyEq ht
    ((rx.rep.length.mul_const _).add ((rx'.rep.length.sub rx.rep.length).mul_const _)) ?_
  filter_upwards [rx.ev, rx'.ev] with i h₁ h₂
  rw [(s.q i).map_whisker_strip g.iso, ← (s.b i).e.map]
  exact (s.b i).twist_strip g h₁ h₂ (le i) hy

end Mixed

def trial : Trial σ where
  Q := L.Q
  e := L.e
  tol := 0
  tol_nonneg := le_rfl
  tol_le := zero_le_one
  sym := L.sym
  total := L.total
  glide := L.glide
  band := L.band
  orth := L.orth
  reg_strip hx hx' h hy := (L.mixed hx hx' h hy).1
  bound_strip hx hx' h hy := (L.mixed hx hx' h hy).2
  twist_strip g _ _ _ _ hx hx' h hy := L.twist hx hx' h hy g


include L in
lemma attain (v : Ticket P → ℝ)
    (h : ∀ j, ∃ f : s.I → ℝ,
      Tendsto f s.U (𝓝 (v j)) ∧ ∀ᶠ i in s.U, f i ≤ (s.b i).score j) :
    ∃ W : Ballot σ, W.tol = 0 ∧ ∀ j, v j ≤ W.score j := by
  let vote {A} (r : Request P A) : L.Q.Cut A := L.lim fun i => (s.b i).vote r
  have good {A} (r : Request P A) :
      L.Q.Reg (vote r) ∧
      ∃ t, t ≤ L.Q.deg (vote r) ∧
        Tendsto (fun i => (s.q i).deg ((s.b i).vote r)) s.U (𝓝 t) := by
    obtain ⟨f, hf, le⟩ := h r.ticket
    obtain ⟨K, hK⟩ := Ballot.bonus_bound σ r
    have ev : ∀ᶠ i in s.U, (s.q i).Reg ((s.b i).vote r) :=
      .of_forall fun i => (s.b i).reg_vote r
    obtain ⟨t, _, ht⟩ := (L.relaxed A).finite_limit ev (hf.sub_const K)
      (le.mono fun i hi => sub_le_iff_le_add.mpr (hi.trans (hK _ _)))
    obtain ⟨hr, hd⟩ := (L.relaxed A).lower (L.r_lim _) ev ht
    exact ⟨hr, t, hd, ht⟩
  let W : Ballot σ := ⟨L.trial, vote, fun r => (good r).1⟩
  have rv {A} (r : Request P A) : L.R (fun i => (s.b i).vote r) (W.vote r) := L.r_lim _
  have read {A} (u : Ref P A) : L.R (fun i => (s.b i).read u) (W.read u) := by
    cases u with
    | old x => exact L.r_e x
    | gen r => exact rv r
    | cyl r B => exact (rv r).right B
    | pre f r => exact (rv r).comap f
  refine ⟨W, rfl, ?_⟩
  rintro ⟨A, r⟩
  obtain ⟨_, hf, le⟩ := h r.ticket
  obtain ⟨t, hd, ht⟩ := (good r).2
  have hl := (rv r).length
  have tint : Tendsto (fun i => ((s.b i).tint r).val ((s.b i).vote r))
      s.U (𝓝 ((W.tint r).val (W.vote r))) :=
    ((((rv r).inf (read r.refs.u)).length).add
      ((rv r).inf (read r.refs.v)).length).const_mul r.refs.w
  exact (le_of_tendsto_of_tendsto hf
    (((ht.add tint).sub (hl.const_mul r.strike)).add ((hl.pow 2).const_mul r.beta)) le).trans
    (add_le_add (sub_le_sub (add_le_add hd le_rfl) le_rfl) le_rfl)

end Cone

theorem closedness : Closedness := by
  constructor
  intro S' P' σ' v h
  let I := Finset (Ticket P') × ℕ
  let U : Ultrafilter I := Ultrafilter.of atTop
  have ge (i₀ : I) : ∀ᶠ i in U, i₀ ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop i₀)
  have ht : Tendsto (fun i : I => i.2) U atTop :=
    tendsto_atTop.mpr fun n => (ge (∅, n)).mono fun _ hi => hi.2
  obtain ⟨δ, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose b tol score using fun i : I => h _ (pos i.2) i.1
  let s' : Sequence σ' := {
    I := I
    U := U
    free := ⟨Prod.snd, ht⟩
    b := b
    zero := squeeze_zero (fun i => (b i).tol_nonneg) tol (lim.comp ht)
  }
  obtain ⟨L⟩ := s'.cone
  refine L.attain v fun j => ?_
  have hf := (lim.comp ht).const_sub (v j)
  rw [sub_zero] at hf
  exact ⟨_, hf, (ge ({j}, 0)).mono fun i hi =>
    sub_le_iff_le_add.mpr (score i j (hi.1 (Finset.mem_singleton_self j)))⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet.Win
