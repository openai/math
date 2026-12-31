module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Prism

/-!
# Local behaviour of the batch

Global window postcondition tested at any site retaining
faces (`Beam`). Includes recovery of copy holdings for all wires
at any vertical displacement where inputs are freely held.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

open Kaleid Kaleid.Air Film Plan Filter
open Real (log exp)
set_option autoImplicit false

variable {lens : Unit} [Observer lens]

open Desk Thin
open scoped RealInnerProductSpace ENNReal Topology

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

variable {X : Type}

/-- The input information. -/
def socket (p : Subject keying X) (z : L → Domain X) :=
  ⨆ (x) (_ : p.Input x), info (x ∘ z)

/-- Beam at a test. -/
structure Beam (A : Angle V) (p : Subject keying X) (l : Multiset (Request keying X))
    {s : Raster V L} (G : Audience s) (z : L → Domain X) : Prop where
  root : A.Root G (info z)
  hi : ∀ i ∈ p.s, A.Bound G .ab 1 true (info (p.x i ∘ z))
  sides : ∀ r ∈ l, A.Bound G r.cut.chart r.cut.r (keep r.cut) (info (r.x ∘ z))

structure Sector (A : Angle V) {s : Raster V L} (G : Audience s)
    (i : Chart) (a b : ℝ) (x : Code L) : Prop where
  lo : A.Bound G i a true x
  hi : A.Bound G i b false x

/-- Agreement with postprojected kernel at this test on these
signals. Notice the use of the *individual* signals for evaluation. -/
def Gloss [DigitLaws] {H} (A : Angle V) {s : Raster V L} (G : Audience s) (K : Device H)
    (k : ℕ) (m : Stripe) (g : Finset ℕ)

    (x : ℕ → L → ℤ) (z : L → ℤ) (y : Cellar g H → L → ℤ) :=
  ∀ (μ : Micro) b, Glaze m
    (K (A.tube G μ) k g (lab b) (fun i => A.img G μ (x i)) (A.img G μ z))
    (A.img G μ (y b))


def Coupled (p : Subject keying X) (keys : Finset Key) (z : L → Domain X) : Prop :=
  info z ≤ socket p z ⊔ ⨆ k : keys, info (pad k.val ∘ z)

def micro : Micro := ⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩

namespace Issued
omit [Nonempty L]

variable {H : ℕ} {K : Device H} {p : Subject keying X} {l : Multiset (Request keying X)}
  {y : Cellar p.s H → Pic keying X}
  {m : Stripe} {δ R : ℝ} {j : Job keying} {T : State j X}
  (ok : Issued K p m δ R T l y)
  [SaveAPI] [DigitLaws]
  {A : Angle V} {s : Raster V L} {G : Audience s} {z : L → Domain X}

include ok

lemma test (h : Beam A p l G z) {d} (copy : G.Sees (0,d) (socket p z)) (μ) :
    T.sees (A.theatre μ h.root j d) :=
  ok.accept _ ⟨fun x hx => copy.mono (le_iSup₂_of_le x hx le_rfl),
    fun _ i => (A.palm μ h.root ..).mpr (h.hi _ i)⟩
    (fun _ i => (A.palm μ h.root ..).mpr (h.sides _ i))

lemma origin (h : Beam A p l G z) (μ) : T.sees (A.theatre μ h.root j 0) :=
  ok.test h (h.root.home.mono (iSup₂_le (fun _ _ => info_map_le ..))) μ


lemma copy_wire (h : Beam A p l G z) {d} (copy : G.Sees (0,d) (socket p z))
    {x} (hx : Cable T R x) : G.Sees (0,d) (info (x ∘ z)) :=
  hx.quiet _ (ok.test h copy micro)

lemma copy (h : Beam A p l G z) {d} (copy : G.Sees (0,d) (socket p z))
    (c : Coupled p T.keys z) : G.Sees (0,d) (info z) :=
  by
    unfold Coupled at c
    refine Audience.Sees.mono ?_ c
    exact copy.sup (.iSup (fun k => ok.copy_wire h copy (ok.pads k.val k.property)))

lemma clipped (h : Beam A p l G z) {x} (hx : Cable T R x) (i) :
    Sector A G i (-R) R (info (x ∘ z)) := by
  have b := hx.clip _ (ok.origin h micro) i
  exact ⟨(A.palm _ h.root ..).mp b.1,(A.palm _ h.root ..).mp b.2⟩

lemma agreement (A : Angle V) :
    ∀ᶠ k in atTop, ∀ (L : Type) [Finite L] (s : Raster V L) (G : Audience s) (z : L → Domain X),
      Beam A p l G z → Gloss A G K k m p.s
        (fun i => p.x i ∘ z) (p.z ∘ z) (fun b => y b ∘ z) :=
  ok.works.mono fun _ hg _ _ _ _ _ lit μ b => hg b _ (ok.origin lit μ)

lemma sector (h : Beam A p l G z) (b) :
    Sector A G .ab m.a m.b (info (y b ∘ z)) := by
  obtain ⟨_,f⟩ := (ok.agreement A).exists
  have b := (f _ _ _ _ h micro b).sector
  exact ⟨(A.palm _ h.root ..).mp b.1,(A.palm _ h.root ..).mp b.2⟩

lemma quiet (h : Beam A p l G z) (c : Coupled p T.keys z)
    (q : G.Quiet A.o (socket p z)) : G.Quiet A.o (info z) := by
  obtain ⟨r,p,v⟩ := q.short
  apply h.root.home.quiet p
  simp only [Audience.On, Apt.site] at v ⊢
  simp at v ⊢
  exact ok.copy h v c

end Issued

variable {p : Subject keying X} {l : Multiset (Request keying X)} {A : Angle V} {w : View V}
  {s : Raster V L} {z : L → Domain X}

omit [VerticalSystem] [Finite L] [Nonempty L] in
lemma socket_eq (p : Subject keying X) (z : L → Domain X) :
    socket p z = info (p.z ∘ z) ⊔ ⨆ i : p.s, info (p.x i.val ∘ z) := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ (rfl|⟨i,m,rfl⟩)
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le ⟨i,m⟩ le_rfl)
  · exact sup_le (le_iSup₂_of_le p.z (.inl rfl) le_rfl)
      (iSup_le fun i => le_iSup₂_of_le _ (.inr ⟨_,i.property,rfl⟩) le_rfl)

def Angle.Wall (A : Angle V) (w : View V) (s : Raster V L) (i a b) :=
  w.Face s (A.ap i) (A.dir a b)

structure Lit (A : Angle V) (p : Subject keying X) (l : Multiset (Request keying X))
    (w : View V) (s : Raster V L) (z : L → Domain X) : Prop where
  root : w.Face s V.ap (-A.o.axis) (info z)
  hi : ∀ i ∈ p.s, A.Wall w s .ab 1 true (info (p.x i ∘ z))
  sides : ∀ r ∈ l, A.Wall w s r.cut.chart r.cut.r (keep r.cut) (info (r.x ∘ z))

omit [Nonempty L] in
lemma beam {G : Audience s} (h : ∀ w ∈ G.team, Lit A p l w s z) : Beam A p l G z :=
  ⟨(G.face_iff ..).mpr (fun _ i => (h _ i).root),
    fun _ k => (G.face_iff ..).mpr (fun _ i => (h _ i).hi _ k),
    fun _ k => (G.face_iff ..).mpr (fun _ i => (h _ i).sides _ k)⟩

variable {M : Type}

omit [VerticalSystem] [Finite L] [Nonempty L] in
lemma Coupled.pull {k} (h : Coupled p k z) (f : M → L) : Coupled p k (z ∘ f) := by
  unfold Coupled at *
  have := Code.pull_mono h f
  simp only [socket_eq,Code.pull_sup,Code.pull_iSup] at this ⊢
  exact this


omit [Nonempty L] in
lemma Lit.more (h : Lit A p l w s z) {t} (k : w.Free t s) : Lit A p l w t z :=
  ⟨h.root.more k, fun _ m => (h.hi _ m).more k, fun _ m => (h.sides _ m).more k⟩

omit [Nonempty L] in
lemma Lit.along (h : Lit A p l w s z) [Finite M] (f : M → L)
    {t} (k : w.Free t (s.pull f)) : Lit A p l w t (z ∘ f) :=
  ⟨h.root.along f k, fun _ m => (h.hi _ m).along f k, fun _ m => (h.sides _ m).along f k⟩

lemma Lit.move [SaveAPI] (h : Lit A p l w s z) (d : ℝ)
    (home : w.Home (s.vert (fun _ => d)) (info z)) :
    Lit A p l w (s.vert (fun _ => d)) z :=
  ⟨h.root.move d home,
    fun _ m => (h.hi _ m).move d (home.mono (info_map_le ..)),
    fun _ m => (h.sides _ m).move d (home.mono (info_map_le ..))⟩


/-- Depends only on the tail of scales. -/
def Later (n : ℕ) (d : Scale → ℝ) :=
  ∀ ⦃σ τ⦄, (∀ i ≥ n, σ i = τ i) → d σ = d τ

omit [VerticalSystem] in
lemma Later.fill {n} {d} (h : Later n d) {p : Scale → ℝ → Prop} (e : Scale.Uses n p)
    (v : ∀ t, ∀ᶠ σ in through, p σ t) : ∀ᶠ σ in through, p σ (d σ) := by
  have empty (m) : ∀ᶠ σ in (Scale.level m : Filter Scale), ∀ i ≥ m, σ i = 0 := by
    induction m with
    | zero => rw [Scale.level]; exact fun _ _ => rfl
    | succ m ih =>
      rw [Scale.level]
      change ∀ᶠ (k : ℕ) in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level m : Filter Scale), ∀ i ≥ m+1, (σ+(k:ℝ) • Scale.axis m) i = 0
      exact .of_forall fun _ => ih.mono fun _ a i hi => by
        simp [a i (le_trans (Nat.le_succ _) hi), Scale.axis,show i ≠ m by omega]
  have step m (l : n ≤ m) : ∀ᶠ σ in (Scale.level m : Filter Scale), p σ (d σ) := by
    induction m,l using Nat.le_induction generalizing d with
    | base =>
      have a := (Scale.eventually_lex (n := n) (P := fun σ => p σ (d 0))
        (fun _ _ e' => congrFun (e e') _)).mp (v _)
      exact (a.and (empty n)).mono fun _ a => (h (τ := 0) a.2).symm ▸ a.1

    | succ m l ih =>
      rw [Scale.level]
      change ∀ᶠ (k : ℕ) in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level m : Filter Scale),
        p (σ + (k:ℝ) • Scale.axis m) (d (σ + (k:ℝ) • Scale.axis m))
      refine .of_forall fun k => (ih (d := fun σ => d (σ + (k:ℝ) • Scale.axis m))
        (fun _ _ c => h fun i hi => by simp [c i hi])).mono fun σ a => ?_
      rw [e (t := σ) (fun i hi => by simp [Scale.axis,(hi.trans_le l).ne])]
      exact a
  change ∀ᶠ m in (Scale.free : Filter ℕ), ∀ᶠ σ in (Scale.level m : Filter Scale), p σ (d σ)
  exact (eventually_ge_atTop n).filter_mono Scale.free_le_atTop |>.mono step


omit [Nonempty L] in
lemma Later.thaw {n} {d} (late : Later n d) {F : Scale → ℝ → Pad V L}
    (e : Scale.Uses n F) {a : Pad V L}
    (h : ∀ (w : View V) r, w.Free (fun σ => F σ r) (still a)) (w : View V) :
    w.Free (fun σ => F σ (d σ)) (still a) := by
  have v w r := (h w r).le
  simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at v
  refine ⟨le_rfl,?_⟩
  rw [ENNReal.ofReal_zero]
  refine le_of_eq (tendsto_nhds_unique (w.tends_gap ..) (fun b hb => ?_))
  have k := late.fill (p := fun σ r => ∀ i, (F σ r w.p i).gap (a w.p i) ∈ b)
    (fun _ _ c => by simp [e c]) (fun r => View.uniform fun i =>
      (View.mk w.p i).tends_gap (fun σ => F σ r) (still a) (by rwa [v]))
  exact k.mono fun σ j => j _

omit [Nonempty L] in
lemma Later.lit {n} {d} (late : Later n d) {F : Scale → ℝ → Pad V L}
    (e : Scale.Uses n F) (h : ∀ w r, Lit A p l w (fun σ => F σ r) z) :
    Lit A p l w (fun σ => F σ (d σ)) z :=
  ⟨fun t u => late.thaw e (fun w r => (h w r).root t u) w,
    fun i v t u => late.thaw e (fun w r => (h w r).hi i v t u) w,
    fun i v t u => late.thaw e (fun w r => (h w r).sides i v t u) w⟩


omit [Nonempty L] in
lemma recenters {x : Code L} {r : ℝ} : w.Sees s (0,r) x ↔ w.Home (s.vert (fun _ => -r)) x := by
  change w.Free s (still (axis x r)) ↔ w.Free (s.vert _) (still (axis x 0))
  have e : still (axis (V := V) x r) = (still (axis x 0)).vert fun _ => r := by
    funext; simp [Raster.vert,still,vert_axis]
  rw [e]; exact View.covers_vert_iff ..

variable [SaveAPI] [DigitLaws]

omit [Nonempty L] in
/-- The local robustness theorem. Only the *input* signals need be held
again at a later site (at a given view); no restriction to
a particular way of continuing the desk. -/
theorem Issued.reception {H : ℕ} {K : Device H} {y m δ R} {j : Job keying} {T : State j X}
    (ok : Issued K p m δ R T l y)
    (h : ∀ w, Lit A p l w s z)
    (c : Coupled p T.keys z)
    {n} (early : Scale.Uses n s)
    {d} (late : Later n d)
    [Finite M] [Nonempty M] (f : M → L) {t : Raster V M}
    (retains : w.Free t ((s.pull f).vert (-d)))
    (home : w.Home t (socket p (z ∘ f))) :
    Lit A p l w t (z ∘ f) := by
  let x := socket p (z ∘ f)
  let F σ (r : ℝ) := ((s σ).pull f).vert (-r) ⊔ axis x 0
  refine Lit.more (s := fun σ => F σ (d σ)) (late.lit ?_ ?_) ?_
  · intro _ _ e; simp [F,early e]

  · intro w r
    let u := s.pull f ⊔ still (axis x r)
    have e : (fun σ => F σ r) = u.vert fun _ => -r := by
      funext; simp [F,u,Raster.vert,Raster.pull,still,vert_axis]
    have k : Lit A p l w u (z ∘ f) := (h w).along f (w.free le_sup_left)
    have q : w.Sees u (0,r) x := w.free le_sup_right
    rw [e]
    have b : Beam A p l (solo w u) (z ∘ f) :=
      beam (by simpa [solo])
    have copy := ok.copy b (d := r) (by simpa [solo, Audience.Sees]) (c.pull f)
    exact k.move _ (recenters.mp (copy _ rfl))
  · exact (retains.sup home).weaken (by simp)

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
