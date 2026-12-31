module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI
import OAI.NumberTheory.Langlands.PriceSector
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Beacon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid

/-! # Through limits -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open Filter Topology CategoryTheory

variable {I : Type} {C : I → TriCat.{0}} {D : TriCat.{0}}
  {l : Filter I} {R : (∀ i, C i) → D → Prop}
  {a : ∀ i, Bow (C i)} {b : Bow D}

namespace Sync
variable {P : ∀ i, Price (C i)} {Q : Price D} (s : Sync l R P a Q b)
include s

lemma low_rep {p q : ℝ} {y : D} (h : Q.Low p y) (pq : p < q) :
    ∃ x, R x y ∧ ∀ᶠ i in l, (P i).Low q (x i) := by
  obtain ⟨_,_,u,_⟩ := Q.bounded y
  obtain ⟨x,r,j⟩ := s.rep (sub_one_lt _) pq ⟨Q.high_ge u,h⟩
  exact ⟨x,r,j.mono fun _ => And.right⟩

lemma ge_rep {p q : ℝ} {y : D} (h : Q.Ge q y) (pq : p < q) :
    ∃ x, R x y ∧ ∀ᶠ i in l, (P i).Ge p (x i) := by
  obtain ⟨_,_,_,v⟩ := Q.bounded y
  obtain ⟨x,r,j⟩ := s.rep pq (lt_add_one _) ⟨h,v⟩
  exact ⟨x,r,j.mono fun _ => And.left⟩

lemma surj (y) : ∃ x, R x y := by
  obtain ⟨_,_,_,v⟩ := Q.bounded y
  obtain ⟨x,r,_⟩ := s.low_rep v (lt_add_one _)
  exact ⟨x,r⟩

lemma sends {P' : ∀ i, Price (C i)} {Q' : Price D} (t : Sync l R P' a Q' b)
    {d : ℝ} {F : ∀ i, C i ⥤ C i} {H : D ⥤ D}
    (op : ∀ ⦃x y⦄, R x y → R (fun i => (F i).obj (x i)) (H.obj y))
    (h : ∀ᶠ i in l, (P i).Sends (P' i) (F i) d) :
    Q.Sends Q' H d where
  ge p y hy p' hp := by
    obtain ⟨q,qh,qk⟩ := exists_between (show p'+d < p by linarith)
    obtain ⟨x,r,v⟩ := s.ge_rep hy qk
    exact t.ge (op r) ((h.and v).mono fun _ e => e.1.ge e.2) (by linarith)
  low p y hy := by
    apply Q'.low_of_forall
    intro p' hp
    obtain ⟨x,r,v⟩ := s.low_rep hy (show p < p'-d by linarith)
    simpa using t.low (op r) ((h.and v).mono fun _ e => e.1.low e.2)

lemma loss [l.NeBot] {δ : ℝ} (h : ∀ᶠ i in l, Loss (P i) (a i).T δ) :
    Loss Q b.T δ where
  phase := s.sends s s.dst (h.mono fun _ w => w.phase)
  mass y := by
    obtain ⟨x,r⟩ := s.surj y
    exact le_of_tendsto_of_tendsto (s.mass (s.dst r)) ((s.mass r).const_mul _)
      (h.mono fun i w => w.mass (x i))

lemma adjacent [l.NeBot] {P' : ∀ i, Price (C i)} {Q' : Price D}
    (t : Sync l R P' a Q' b) (h : ∀ᶠ i in l, Adjacent (P i) (P' i)) :
    Adjacent Q Q' where
  sends := s.sends t (F := fun _ => 𝟭 _) (fun _ _ v => v) (h.mono fun _ w => w.sends)
  mass_le y := by
    obtain ⟨x,r⟩ := s.surj y
    exact le_of_tendsto_of_tendsto (t.mass r) ((s.mass r).const_mul _)
      (h.mono fun i w => w.mass_le (x i))
  mass_ge y := by
    obtain ⟨x,r⟩ := s.surj y
    exact le_of_tendsto_of_tendsto (s.mass r) ((t.mass r).const_mul _)
      (h.mono fun i w => w.mass_ge (x i))

end Sync

variable [l.NeBot] {P : ∀ i, ℝ → Price (C i)} {Q : ℝ → Price D}
  {f : ∀ i, C i → ℝ} {χ : D → ℝ} {G : Grid}
  {g : ℕ} {r s M : ℝ} {u : I → ℝ}
  (sy : ∀ h, 1 ≤ h → Sync l R (P · h) a (Q h) b)
include sy

lemma Grid.ready.limit (h : ∀ᶠ i in l, G.ready (P i)) : G.ready Q :=
  fun _ hu => (sy _ hu).adjacent (sy _ (one_le_mul_of_one_le_of_one_le hu G.base.le))
    (h.mono fun _ w => w _ hu)

lemma Rate.limit (h : ∀ᶠ i in l, Rate (P i) g (a i) r) :
    Rate Q g b r where
  nonneg := h.exists.elim fun _ w => w.nonneg
  src _ ht := (sy _ ht).sends (sy _ ht) (sy _ ht).src (h.mono fun _ w => w.src _ ht)
  loss t δ ht p d w := (sy t ht).loss (h.mono fun _ v => v.loss t δ ht p d w)

lemma Socket.limit (hu : Tendsto u l (𝓝 s)) (hs : 0 < s)
    (h : ∀ᶠ i in l, Socket (P i) g (a i) r (u i)) :
    Socket Q g b r s where
  toRate := Rate.limit sy (h.mono fun _ w => w.toRate)
  pos := hs
  z t ht y := by
    have s := sy t ht
    obtain ⟨x,v⟩ := s.surj y
    exact tendsto_nhds_unique_of_eventuallyEq (s.z (s.src v)) (hu.smul (s.z v))
      (h.mono fun i w => w.z t ht (x i))
  rank t ht j hj hj' p q hq y hy := by
    have s := sy t ht
    obtain ⟨m,hm,hm'⟩ := exists_between hq
    obtain ⟨x,v,k⟩ := s.low_rep hy hm
    exact tendsto_nhds_unique_of_eventuallyEq (s.rank (s.src v) j p) (hu.mul (s.rank v j p))
      ((h.and k).mono fun i w => w.1.rank t ht j hj hj' p m hm' _ w.2)

variable (lim : ∀ ⦃x y⦄, R x y → Tendsto (fun i => f i (x i)) l (𝓝 (χ y)))
include lim

lemma Beam.by_sync {c e e' : ℝ} (he : e < e')
    (h : ∀ᶠ i in l, Beam (P i) G (a i) (f i) r c e) :
    Beam Q G b χ r c e' := by
  intro n j hj hj' p y hy
  have s := sy _ (G.one_pow n)
  obtain ⟨x,v,k⟩ := s.rep (by linarith : p+e < _) (by linarith : _ < p+1-e) hy
  exact le_of_tendsto_of_tendsto (lim v).abs
    (((s.rank v j p).const_mul _).add ((s.mass v).const_mul _))
    ((h.and k).mono fun i w => w.1 n j hj hj' w.2)

lemma Passive.by_sync (hu : Tendsto u l (𝓝 s))
    (h : ∀ᶠ i in l, Passive (a i) (f i) (u i)) :
    Passive b χ s := by
  intro y
  obtain ⟨x,v⟩ := (sy 1 le_rfl).surj y
  exact tendsto_nhds_unique_of_eventuallyEq (lim ((sy 1 le_rfl).src v)) (hu.mul (lim v))
    (h.mono fun i w => w (x i))


lemma Lamp.by_sync (hu : Tendsto u l (𝓝 s)) (hc : IsCharge χ)
    (hp : ∀ᶠ i in l, G.ready (P i))
    (w : ∀ᶠ i in l, Socket (P i) G.g (a i) r (u i))
    (hm : 0 < M) (hb : ∀ᶠ i in l, ∀ X, |f i X| ≤ M * (P i 1).mass X)
    (h : ∀ᶠ i in l, Lamp (P i) G (a i) (f i) (u i)) :
    Lamp Q G b χ s where
  charge := hc
  passive := Passive.by_sync sy lim hu (h.mono fun _ k => k.passive)
  beacon := by
    refine ⟨r, cost G.s * M, Beam.by_sync sy lim (by norm_num : (1:ℝ)/8 < 7/16) ?_⟩
    filter_upwards [hp,w,hb,h] with i p s b l
    exact l.beam p s hm b

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
