module

public import OAI.NumberTheory.Beal.ProbeCalculus.Partition
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Filter Cone ProbeCalculus Asymptotic

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {G : Type} [AddCommGroup G] [Finite G]
  {I J J' T : Sector}

private lemma fresh
    (R : Read L (fun _ => A)) {f : X → G} (hf : A.Typed I f)
    (h : T ≤ I) {P Q : Probe L I (fun _ => G)}
    (hle : P ≤ Q)
    (hfresh : P.res T = .tap 0)
    (hdef : Q.defect P = (Q.res T).defect (.tap 0)) :
    (R.left (fun _ => Env.atom T G) ⊔ Q.read (fun _ z => f z.1 + z.2)).cost =
      (R ⊔ P.read (fun _ => f)).cost + Q.defect P := by
  let B := Env.atom T G
  let g (z : X × G) := f z.1 + z.2
  have htyp : (A.prod B).Typed I g :=
    fun _ _ e => congrArg₂ _ (hf e.1) (e.2 h)
  have hf' : ∀ᶠ _ in u.toFilter, A.Typed I f := .of_forall fun _ => hf
  have hg : ∀ᶠ _ in u.toFilter, (A.prod B).Typed I g := .of_forall fun _ => htyp
  have hfst : ∀ᶠ _ in u.toFilter, (A.prod B).Local A Prod.fst :=
    .of_forall fun _ => Env.local_fst
  -- The old probe is invariant under noise.
  have eq : (P.read (fun _ => f) : Read L (fun _ => A)).left (fun _ => B) =
      P.read (fun _ => g) := by
    refine Read.ext fun W z hz => ?_
    rw [World.sees_comap hfst, World.sees_read hf', World.sees_read hg]
    have hy : W.Has P (fun i w => (z i w).2) :=
      ((World.has_res h).mp (by
        rw [hfresh, World.has_tap]
        exact World.assigns_atom.mp (World.assigns_prod.mp hz).2)).2
    exact ⟨fun ⟨_, _, hx⟩ => ⟨hz, hx.add hy⟩,
      fun ⟨_, hx⟩ => ⟨hz, (World.assigns_prod.mp hz).1,
        (hx.sub hy).congr (.of_forall fun _ => by ext; simp [g])⟩⟩
  unfold Read.left at eq
  apply le_antisymm
  · rw [← Read.cost_left (fun _ => B) (R ⊔ _)]
    unfold Read.left
    rw [Read.comap_sup hfst, eq]
    exact ((Probe.read_ub hg Q P).sup_left _).cost
  · rw [hdef, ← Probe.cost_read_id]
    refine Read.cost_decouple' ?_ (Q.read (fun _ => f)) ?_
    · unfold Read.left
      rw [Read.comap_sup hfst, eq]
      exact sup_le_sup_left (Probe.read_mono hg hle) _
    -- The new probe, if available also on x, recovers its restriction on y.
    · refine Read.le_iff.mpr fun W z hz => ?_
      have hg := ((World.sees_read hg).mp (World.sees_sup.mp (World.sees_sup.mp hz).1).2).2
      have hx := ((World.sees_read hf').mp
        ((World.sees_comap hfst).mp (World.sees_sup.mp hz).2).2).2
      rw [World.sees_comap (.of_forall fun _ => Env.local_snd),
        World.sees_read (.of_forall fun _ => Env.typed_atom),
        World.has_res h]
      have hy := (World.assigns_prod.mp hz.assigns).2
      exact ⟨hz.assigns, hy, (World.assigns_atom.mp hy).1,
        (hg.sub hx).congr (.of_forall fun _ => by ext; simp [g])⟩

/-- Growing the mask from `J` to `J'` while adding independent noise. -/
public lemma grow_mask
    (R : Read L (fun _ => A)) {f : X → G} (hf : A.Typed I f)
    (hs : J'.Bisect J T) (hi : J' ≤ I) {t : ℝ} (ht : 0 ≤ t) :
    (R.left (fun _ => Env.atom T G) ⊔
      (Probe.mask (I := I) J' 0 (up t)).read (fun _ z => f z.1 + z.2)).cost =
        (R ⊔ (Probe.mask (I := I) J 0 (up t)).read (fun _ => f)).cost +
          const u (T.mass * t * Real.log (Nat.card G)) := by
  let m (U : Sector) : Probe L I (fun _ => G) := Probe.mask U 0 (up t)
  have hl := hs.left_le.trans hi
  have hr := hs.right_le.trans hi
  have hon {U : Sector} (hu : U ≤ J') : (m J').res U = Probe.tap (up t) := by
    rw [← Probe.res_res _ hi hu, Probe.res_mask _ _ hi, Probe.res_tap _ hu]
  have hle : m J ≤ m J' :=
    (Probe.focus_le_iff hl (Probe.tap_le_mask hi (fun _ _ => by simp [ht]))).mpr
      (hon hs.left_le).ge
  have len {U : Sector} (hu : U ≤ I) :
      (m U).len = const u (U.mass * t * Real.log (Nat.card G)) := by
    simpa [Probe.len_tap, mk_const, m, Probe.mask] using Probe.cap_focus
      (Probe.tap (up t) : Probe L U (fun _ => G)) 0 hu
  have cost : (m J').defect (m J) = const u (T.mass * t * Real.log (Nat.card G)) := by
    have mass : J'.mass = J.mass + T.mass :=
      hs.elim (fun h => h.mass) fun h => h.mass.trans (add_comm ..)
    rw [Probe.defect_of_ge hle, len hi, len hl, mass, ← map_sub]
    congr 1
    ring
  rw [← cost]
  refine fresh R hf hr hle (Probe.res_mask_apart _ _ hl hr hs.apart) ?_
  rw [cost, hon hs.right_le, Probe.defect_of_ge (Probe.tap_mono (by simp [ht]))]
  simp [Probe.len_tap, mk_const]

end OAI.NumberTheory.Beal.WindowPrice
