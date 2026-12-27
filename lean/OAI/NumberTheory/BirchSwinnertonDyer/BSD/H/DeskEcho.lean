module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PState.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Core

/-!
# Comparison through a cut

To compare prices through a cut in presence of late additions, use
an "echo": a recession-price partner completing the scales, which
retains access to the key that determines added observations.
Its fee bounds any price increase.

Also the entropy bound from restricting to early slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Scales
variable {b : ℕ}

lemma splice_clip (b : ℕ) (s r t : Scales) :
    splice b s t + clip b r = splice b (s+r) t := by
  funext i; dsimp [splice,clip]; split <;> simp

namespace PState
variable [Finite Λ]

def Echo (S : PState F Λ) (b : ℕ) (f : Λ → A) (t : Scales)
    (L : Scales → Config F Λ) (fee : ℝ) : Prop :=
  ∃ R : Scales → Config F Λ,
    (∀ s, (R s).Holds 0 f) ∧
    (∀ s, Config.Join (L s) (R s) (S.eval (splice b (s+s) t))) ∧
    Tendsto (fun s => price none (R s) - price none ((S.face b).eval s)) stream (𝓝 fee)

variable {S T : PState F Λ} {f : Λ → A} {L : Scales → Config F Λ} {fee : ℝ} {t : Scales}

lemma Cut.echo (h : S.Cut b f) (t : Scales) :
    S.Echo b f t (fun s => S.eval (splice b s t)) 0 := by
  refine ⟨_, h.holds, ?_, by simp⟩
  intro s
  rw [eval_face, ← splice_clip]
  exact S.join ..

lemma Echo.compare [Nonempty Λ] (h : S.Echo b f t L fee) (hs : S.Cut b f)
    (c : Channel F) {W : Config F Λ} (hw : W.Access f) {a} (ha : fee < a) :
    ∀ᶠ s in stream, price c (S.shop b t W s) - price c (L s + W) < a := by
  obtain ⟨R,hold,j,lim⟩ := h
  let z := S.face b
  let u := z.flow c (S.shop b t W) - z.loss c
  have hr : Tendsto (fun s => price none (R s) - z.lin s) stream (𝓝 fee) := by
    simpa only [z,add_zero, sub_add_sub_cancel] using lim.add z.correction.tends_zero
  have g := hs.tame t hw
  have total := ((g.tends_lin c).sub_const u).add hr
  rw [show _ - u = 0 from sub_self u,zero_add] at total
  filter_upwards [total.eventually (gt_mem_nhds ha)] with s h
  have lo := g.minimal c (s+s)
  have hi := ((j s).add (.self W)).recession c
  rw [(hw.spare (hold s)).price_eq] at hi
  change price c (S.shop b t W (s+s)) ≤ _ at hi
  rw [map_add] at lo
  change price c _ - z.lin s - u + (price none (R s) - z.lin s) < a at h
  change u ≤ _ - (z.lin s + z.lin s) at lo
  linarith

lemma Echo.pay_le [Nonempty Λ]
    (h : S.Echo b f t (fun s => T.eval (splice b s t)) fee)
    (hs : S.Cut b f) (ht : T.Cut b f) (e : S.face b = T.face b)
    (c : Channel F) {W : Config F Λ} (hw : W.Access f) :
    S.pay b t c W - T.pay b t c W ≤ fee := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  have lim := (hs.tends t c hw).sub (ht.tends t c hw)
  simp only [e,sub_sub_sub_cancel_right] at lim
  exact le_of_tendsto lim ((h.compare hs c hw ha).mono fun _ p => p.le)

/-- Bilateral comparison allows settlement. -/
structure Swing (S T : PState F Λ) (b : ℕ) (f : Λ → A) : Prop where
  left : S.Cut b f
  right : T.Cut b f
  face : S.face b = T.face b
  echo (t : Scales) :
    ∃ fee, S.Echo b f t (fun s => T.eval (splice b s t)) fee ∧
      T.Echo b f t (fun s => S.eval (splice b s t)) (-fee)

lemma Cut.swing (h : S.Cut b f) : S.Swing S b f :=
  ⟨h,h,rfl,fun t => ⟨0,h.echo t,by simpa using h.echo t⟩⟩

lemma Swing.settle [Nonempty Λ] (h : S.Swing T b f) {R : PState F Λ} (r : R.Later b f) :
    potential (S+R) = potential (T+R) := by
  choose d hd gd using h.echo
  apply h.left.settle h.right r (by rw [h.face]) (by rw [h.face]) d
  intro t c W hw
  linarith [(hd t).pay_le h.left h.right h.face c hw, (gd t).pay_le h.right h.left h.face.symm c hw]

namespace Rack
variable {D E : I → Type} (g : Rack Λ D) [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
  {S T : ∀ i, PState F (D i)} {f : ∀ i, D i → E i}

lemma echo {L : ∀ i, Scales → Config F (D i)} {fee : I → ℝ}
    (h : ∀ i, (S i).Echo b (f i) t (L i) (fee i)) :
    (g.pile S).Echo b (g.vec f) t (fun s => g.stack fun i => L i s) (∑ i, fee i) := by
  choose R hr j lim using h
  refine ⟨_, fun s => g.held fun i => hr i s, ?_, ?_⟩
  · intro s
    rw [eval_pile]
    exact g.stack_join fun i => j i s
  · rw [face_pile]
    exact g.tends_stack _ _ _ _ lim

lemma swing (h : ∀ i, (S i).Swing (T i) b (f i)) :
    (g.pile S).Swing (g.pile T) b (g.vec f) where
  left := g.cut fun i => (h i).left
  right := g.cut fun i => (h i).right
  face := by simp [face_pile,fun i => (h i).face]
  echo t := by
    choose d hd gd using (fun i => (h i).echo t)
    simp only [eval_pile]
    exact ⟨_,g.echo hd, by simpa using g.echo gd⟩

end Rack
end PState

/-! ## Copying fare -/
namespace Config
variable [Finite Λ] [Nonempty Λ]

omit [Nonempty Λ] in
def fare (W : Config F Λ) (f : Λ → A) (x : Base) :=
  price none (.record x.place f ::ₘ W) - price none W

lemma fare_shift (W : Config F Λ) (u : Base) (f : Λ → A) (x : Base) :
    (W.shift u).fare f x = W.fare f (x-u) := by
  unfold fare
  rw [← price_shift _ (.record (Base.place (x-u)) f ::ₘ W) u,
    shift_cons, Obs.shift_record_base, sub_add_cancel, price_shift]

lemma Spare.fare {W R : Config F Λ} (h : W.Spare R) (f : Λ → A) (x : Base) :
    Config.fare (W+R) f x = W.fare f x := by
  unfold Config.fare
  rw [h.price_eq, ← Multiset.cons_add, (h.mono (Multiset.le_cons_self ..)).price_eq]

end Config

lemma PState.Rack.fare {D : I → Type} [Finite Λ] (g : Rack Λ D) [Fintype I]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    (W : ∀ i, Config F (D i)) (i) (f : D i → A) (x) :
    (g.stack W).fare (f ∘ g.p i) x = (W i).fare f x := by
  simpa only [Config.fare,Config.pull_singleton, Obs.pull_record, Config.plus_singleton] using
    g.diff_stack W i {Obs.record x.place f} none

lemma PState.Cut.fare_clip [Finite Λ] [Nonempty Λ]
    {S R : PState F Λ} {f : Λ → A} (h : S.Cut b f) (r : R.Later b f) (s) (z : Λ → B) (x) :
    (eval (S+R) (clip b s)).fare z x = ((S.face b).eval s).fare z x := by
  have eq : R.eval (clip b s) = (R.eval s).dilate 0 := by
    rw [clip,splice_right r.supp.dep,← eval_times,zero_smul]
  rw [eval_add,eq,← eval_face]
  exact ((r.access.eval s).spare (h.holds s)).fare z x

namespace Stock
variable (X : Stock F A)

lemma fare (d) :
    Tendsto (fun s => (X.state.eval s).fare X.sym d) stream (𝓝 (X.entropy d)) := by
  simpa [entropy,Config.fare,Config.plus_singleton] using X.tendsto_through none {Obs.record d.place id}

lemma fare_map (f : A → B) (d) :
    Tendsto (fun s => (X.state.eval s).fare (f ∘ X.sym) d) stream (𝓝 ((X.map f).entropy d)) :=
  (X.map f).fare d

def booth (b : ℕ) (d : Base) (t s : Scales) : Config F X.Label :=
  .record d.place X.sym ::ₘ X.state.eval (splice b s t)

lemma price_booth (b c t s) :
    price c (X.booth b 0 t s) = price c (X.state.eval (splice b s t)) :=
  (X.holds _).price_record c

lemma join_booth (b d d' t s r) :
    Config.Join (X.booth b d t s) (X.booth b d' 0 r) (X.booth b (d+d') t (s+r)) := by
  unfold booth
  rw [← splice_clip]
  exact .cons (X.state.join ..) (Config.Join.record ..)

lemma tame_booth (b d t) : (X.state.face b).Tame (X.booth b d t) := by
  refine ⟨⟨b,?_⟩, X.booth b 0 0, fun c s => by rw [price_booth,PState.eval_face,clip],
    fun s r => by simpa using X.join_booth b d 0 t s r⟩
  intro s r h
  have : splice b s t = splice b r t := by
    funext; dsimp [splice]; split; exact h _ ‹_›; rfl
  simp [booth,this]

def boothFee (b : ℕ) (d : Base) (t : Scales) : ℝ :=
  (X.state.face b).flow none (X.booth b d t)

lemma boothFee_zero (b) : X.boothFee b 0 0 = 0 := by
  exact Tendsto.limUnder_eq (by simp [price_booth,PState.eval_face,clip])

lemma boothFee_le (b d t) :
    X.boothFee b d t ≤ X.boothFee b 0 t + X.boothFee b d 0 :=
  (X.tame_booth ..).through_le (X.tame_booth ..) (X.tame_booth ..) _ (fun s => by
    simpa using (X.join_booth b 0 d t s s).recession none)

lemma tendsto_booth (b d t) :
    Tendsto (fun s => (X.state.eval (splice b s t)).fare X.sym d) stream
      (𝓝 (X.boothFee b d t - X.boothFee b 0 t)) := by
  have h := ((X.tame_booth b d t).tends none).sub ((X.tame_booth b 0 t).tends none)
  simp only [sub_sub_sub_cancel_right,price_booth] at h
  exact h

/-- Entropy bounded by limiting fare at a clipped stock. -/
lemma entropy_clip_le (b d) {r : ℝ}
    (h : Tendsto (fun s => (X.state.eval (clip b s)).fare X.sym d) stream (𝓝 r)) :
    X.entropy d ≤ r := by
  rw [tendsto_nhds_unique h (X.tendsto_booth b d 0), boothFee_zero, sub_zero]
  exact le_of_tendsto ((lex_splice b).outer (X.fare d) (.of_forall (X.tendsto_booth b d)))
    (.of_forall fun t => sub_le_iff_le_add'.mpr (X.boothFee_le b d t))

end Stock

/-! ## Lower bound by a negative-fee echo -/
namespace Config

open PState (Reads)

/-- L is obtainable from W by copying at x (and erasing some tiny observations). -/
def After (W L : Config F Λ) (z : Λ → B) (x : Base) : Prop :=
  ∃ U V : Config F Λ, L + U = W + V ∧ U.Tiny ∧ V.Tiny ∧
    ∀ o ∈ V, o.2.center = x.place ∧ Reads z o.1.sym

namespace After
variable {W L : Config F Λ} {z : Λ → B} {x : Base}

lemma refl (W : Config F Λ) (z : Λ → B) (x) : After W W z x :=
  ⟨0,0,rfl,by simp [Tiny]⟩

lemma record {y : Point}
    (h : Obs.record x.place z ::ₘ W = Obs.record y z ::ₘ L) : After W L z x :=
  ⟨_, _, by rw [plus_singleton,plus_singleton,h], tiny_rec y z, tiny_rec x.place z, by
    intro _ hm
    rw [Multiset.mem_singleton.mp hm]
    exact ⟨rfl, .self z⟩⟩

lemma le [Finite Λ] [Nonempty Λ] (h : After W L z x) (R : Config F Λ) :
    price none (L+R) ≤ price none (.record x.place z ::ₘ (W+R)) := by
  obtain ⟨U,V,e,u,v,g⟩ := h
  refine (u.price_le ..).trans ?_
  rw [add_right_comm,e,add_right_comm,← plus_singleton]
  refine price_weaken (fun o ho => ⟨v o ho, ?_⟩) (tiny_rec _ _) _
  rw [plus_singleton,(g o ho).1]
  exact (holds_rec _ _ z).det (g o ho).2

private lemma tiny_pull (h : W.Tiny) (p : Λ' → Λ) : (W.pull p).Tiny := by
  intro _ hm
  obtain ⟨o,m,rfl⟩ := Multiset.mem_map.mp hm
  exact h o m

lemma pull (h : After W L z x) (p : Λ' → Λ) {z' : Λ' → A} (r : Reads z' (z ∘ p)) :
    After (W.pull p) (L.pull p) z' x := by
  obtain ⟨U,V,e,u,v,g⟩ := h
  refine ⟨_,_, by rw [← pull_add_config,e,pull_add_config], tiny_pull u p, tiny_pull v p, ?_⟩
  intro _ hm
  obtain ⟨o,m,rfl⟩ := Multiset.mem_map.mp hm
  exact ⟨(g o m).1,r.trans ((g o m).2.pull p)⟩

lemma sum [Fintype I] {W L : I → Config F Λ} (h : ∀ i, After (W i) (L i) z x) :
    After (∑ i, W i) (∑ i, L i) z x := by
  choose U V e u v g using h
  refine ⟨_,_, by simp [← Finset.sum_add_distrib,e],
    (tiny_sum Finset.univ U).mpr (fun i _ => u i),
    (tiny_sum Finset.univ V).mpr (fun i _ => v i), ?_⟩
  intro o ho
  obtain ⟨i,_,m⟩ := Multiset.mem_sum.mp ho
  exact g i o m
end After
end Config

namespace PState
variable [Finite Λ]

/-- Guarantee a lower bound on cost to copy z at the indicated position:
echo with the resulting L. -/
def Earns (S : PState F Λ) (b : ℕ) (f : Λ → A) (z : Λ → B)
    (x : Scales → Base) (r : ℝ) : Prop :=
  ∀ t, ∃ L, S.Echo b f t L (-r) ∧ ∀ s,
    (S.eval (splice b s t)).After (L s) z (x (splice b s t))

lemma Cut.earns_zero {S : PState F Λ} {f : Λ → A} (h : S.Cut b f) (z : Λ → B) (x) :
    S.Earns b f z x 0 := by
  intro t
  rw [neg_zero]
  exact ⟨_,h.echo _,fun _ => .refl _ _ _⟩

lemma Rack.earns {D E G : I → Type} (g : Rack Λ D)
    [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {S : ∀ i, PState F (D i)} {f : ∀ i, D i → E i} (w : ∀ i, D i → G i)
    {z : Λ → B} {x : Scales → Base} {r : I → ℝ}
    (h : ∀ i, (S i).Earns b (f i) (w i) x (r i))
    (hz : ∀ i, Reads z (w i ∘ g.p i)) :
    (g.pile S).Earns b (g.vec f) z x (∑ i, r i) := by
  intro t
  choose L e a using fun i => h i t
  rw [← Finset.sum_neg_distrib]
  refine ⟨_,g.echo e,fun s => ?_⟩
  rw [eval_pile]
  exact Config.After.sum fun i => (a i s).pull _ (hz i)

lemma Earns.le [Nonempty Λ] {S R : PState F Λ} {f : Λ → A} {z : Λ → B} {x : Scales → Base}
    {r d : ℝ} (h : S.Earns b f z x r) (hs : S.Cut b f) (hr : R.Later b f)
    (lim : Tendsto (fun s => (eval (S+R) s).fare z (x s)) stream (𝓝 d)) :
    r ≤ d := by
  refine le_of_forall_lt_imp_le_of_dense fun p hp => ge_of_tendsto lim ((lex_splice b _).mpr ?_)
  refine .of_forall fun t => ?_
  obtain ⟨L,e,a⟩ := h t
  filter_upwards [e.compare hs none (hr.access.eval t) (neg_lt_neg hp)] with s cmp
  rw [Config.fare, hr.splice, shop]
  rw [shop] at cmp
  linarith [(a s).le (R.eval t)]

end PState
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
