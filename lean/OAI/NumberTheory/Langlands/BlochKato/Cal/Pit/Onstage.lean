module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Players

/-!
# On stage

Generic release and dye. Passage from aperture fees released
at cells to pluck/solo conclusions.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter Grant

variable {D : Hub} {μ : Mission} {K : Keyboard μ}
  {m n : ℕ} {I : Type} {p : Run I}

abbrev Present {k} (X : Clip m n (Bar D k)) :=
  ∀ a b, Proper D k (X a b).2

lemma Sound.present {X : Trail D m n} (h : Sound (folio D) X) :
    ∀ᶠ k in home.f, Present (X k) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (folio D).proper (h i j).known

lemma Hoop.present (H : Hoop K) (G : Glyph μ m n)
    (p : Run I) (c : ∀ i, (H.band (p.k i)).Cell) :
    ∀ᶠ i in p.f, Present (H.ink G _ (c i)) := by
  have : ∀ k, Nonempty (H.band k).Cell := fun k => (H.band k).p.nonempty
  exact (p.tendsto.eventually (ev_path (fun k j => Present (H.ink G k j))
    (fun j => (H.tracks 1 G j).sound.present))).mono fun _ e => e _

namespace Bank

variable (B : Bank K) {a b : Tags μ} {d w : Fogs μ.g p}

lemma pluck (s : Scene d w) (l : inner μ a < inner μ b)
    {v} (g : tiny p ≤ v)
    {X : ∀ i, Clip (dim μ b) (dim μ a) (Bar μ.D (p.k i))}
    (u : ∀ᶠ i in p.f, Present (X i))
    (e : Awake K.toKit v (B.actor a) (B.actor b) d (fun i => play (X i))) :
    B.manuscript.Pluck d v a b (fun i => (X i).map (physical _ _))
      (fun i => (X i).map (actual _ _)) :=
  ⟨fun i => (X i).map (formal _ _),
    u.mono (fun _ t j k => (t j k).bead l),
    e.ring g (B.sung _) (B.sung _) s⟩

lemma pairSolo (s : Scene d w) (l : inner μ a < inner μ b)
    {X : ∀ i, Clip (dim μ b) (dim μ a) (Bar μ.D (p.k i))}
    (u : ∀ᶠ i in p.f, Present (X i))
    (e : Awake K.toKit (tiny p) (B.actor a) (B.actor b) d (fun i => play (X i)))
    {A : ℕ → Clip (dim μ b) (dim μ a) ℂ}
    (t : ∀ᶠ i in p.f, (X i).map (actual _ _) = A (p.k i)) :
    B.manuscript.PairSolo a b A :=
  Score.pairSolo s ((B.pluck s l (fun _ h => h) u e).congr (.of_forall fun _ => rfl) t)

lemma colSolo (s : Scene d w)
    {h : Horn} (l : 0 < h.rank) (m : 0 < h.level)
    {X : ∀ i, Clip (dim μ a) 1 (Bar μ.D (p.k i))}
    (u : ∀ᶠ i in p.f, Present (X i))
    (e : Awake K.toKit (tiny p) (K.probe h) (B.actor a) d (fun i => beltIn (X i)))
    {A : ℕ → Matrix (Sq (dim μ a)) Unit ℂ}
    (t : ∀ᶠ i in p.f, toColumn ((X i).map (actual _ _)) = A (p.k i)) :
    B.manuscript.ColSolo a A := by
  refine ⟨h,l,m,_,p,d,w,
    fun i => (toColumn (X i)).map (physical _ _),
    fun i => (toColumn (X i)).map (formal _ _),
    s,(u.and t).mono ?_, ?_⟩
  · intro i z j k
    beta_reduce
    rw [← z.2]
    exact (z.1 j sole).bead (inner_bounds μ a).1
  · refine Pays.congr (e.ring (fun _ x => x) (K.probe_air _) (B.sung _) s)
      (.of_forall fun i => ?_)
    beta_reduce
    rw [beltIn_bus]

lemma rowSolo (s : Scene d w)
    {X : ∀ i, Clip 1 (dim μ a) (Bar μ.D (p.k i))}
    (u : ∀ᶠ i in p.f, Present (X i))
    (e : Awake K.toKit (tiny p) (B.actor a) (K.probe hushMic) d (fun i => beltOut (X i)))
    {A : ℕ → Matrix Unit (Sq (dim μ a)) ℂ}
    (t : ∀ᶠ i in p.f, toRow ((X i).map (actual _ _)) = A (p.k i)) :
    B.manuscript.RowSolo a A := by
  refine ⟨hushMic, show (-1:ℤ)<0 by decide, show 81<82 by decide, _,p,d,w,
    fun i => (toRow (X i)).map (physical _ _),
    fun i => (toRow (X i)).map (formal _ _),
    s,(u.and t).mono ?_, ?_⟩
  · intro i z j k
    beta_reduce
    rw [← z.2]
    exact (z.1 sole k).bead ((inner_bounds μ a).2.trans_lt (by decide : 80 < 82))
  · exact e.ring (fun _ x => x) (B.sung _) (K.probe_air _) s

lemma paid (p : Run I) (l : inner μ a < inner μ b)
    {J : ℕ → Type} [∀ k, Nonempty (J k)]
    (X : ∀ k, J k → Clip (dim μ b) (dim μ a) (Bar μ.D k))
    {u : ∀ k, J k → Prop}
    (h : ∀ j : ∀ k, J k, (∀ᶠ k in home.f, u k (j k)) →
      Sound (folio μ.D) (fun k => X k (j k)) ∧
      Sings (tiny home) (B.actor a) (B.actor b) (fun k => play (X k (j k))))
    (j : ∀ i, J (p.k i)) (e : ∀ᶠ i in p.f, u (p.k i) (j i)) :
    B.manuscript.Pluck (clear μ.g p) (tiny p) a b
      (fun i => (X _ (j i)).map (physical _ _))
      (fun i => (X _ (j i)).map (actual _ _)) := by
  refine B.pluck clear_scene l (fun _ x => x) ?_
    (awake_funded (fun k c => play (X k c)) (fun _ t => (h _ t).2) e)
  have f : ∀ᶠ k in home.f, ∀ c, u k c → Present (X k c) := by
    refine ev_path _ fun c => ?_
    by_cases t : ∀ᶠ k in home.f, u k (c k)
    · exact (h c t).1.present.mono fun _ z _ => z
    · exact (Ultrafilter.eventually_not.mpr t).mono fun _ z a => (z a).elim
  exact ((p.tendsto.eventually f).and e).mono fun _ ⟨z,t⟩ => z _ t

lemma pay_scalar (p : Run I) (a : Kinds μ) {l t} (m : l < t)
    (x : ℕ → ℂ → μ.D.R)
    (h : ∀ z, Room z → Good μ.D (fun k => x k (z k)))
    {z : I → ℂ} {C : ℝ} (e : ∀ᶠ i in p.f, ‖z i‖ ≤ C) :
    B.manuscript.Pluck (clear μ.g p) (tiny p) (slot μ a l) (slot μ a t)
      (fun i => crest _ (μ.D.red (p.k i) (x (p.k i) (z i))))
      (fun i => crest _ (μ.D.active (x (p.k i) (z i)))) := by
  refine (B.paid p (ink_step _ m)
    (a := slot μ a l) (b := slot μ a t)
    (J := fun _ => ℂ) (fun k c => twin μ.D _ k (x k c))
    (u := fun _ c => ‖c‖ ≤ C) ?_ z e).congr
    (.of_forall fun _ => map_crest ..) (.of_forall fun _ => map_crest ..)
  intro j u
  have g := h j (show home.M _ _ from (Run.M.const C).lower
    (u.mono fun _ y => ⟨norm_nonneg _,y⟩))
  exact ⟨(Tracks.crest (Alias.doubled (p := 1) g) _).sound,B.scalar a m g⟩

lemma col_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n) :
    (colPin (1 : Tabloid n R)).map f = colPin 1 := by
  refine Matrix.ext fun i j => ?_
  simp [colPin,Matrix.one_apply]

lemma dyed : B.manuscript.Dyed μ.P (paint μ.D) where
  toBright := bright μ.D
  scalar p a _ _ m _ w := by
    cases w with
    | const b =>
      exact B.pay_scalar p a m (fun _ _ => b) (fun _ _ => Good.fixed b)
        (z := fun _ => 0) (C := 0) (.of_forall fun _ => by simp)
    | @dyed b u z h =>
      exact B.pay_scalar p a m (fun k v => b * paint μ.D k v)
        (fun _ r => (Good.fixed b).mul (paint_good _ r))
        (z := u) (h.norm.eventually (ge_mem_nhds (show ‖z‖ < ‖z‖ + 1 by linarith)))
  column p r :=
    (B.paid p (a := slot μ .source 1) (b := slot μ (.d r μ.P.j₀) 1)
      (ink_jump (by decide : (0 : Block)<2) _ _)
      (J := fun _ => Unit) (fun _ _ => colPin 1)
      (u := fun _ _ => True)
      (fun _ _ => ⟨(col_tracks 1 _).sound,B.lead_column r⟩)
      (fun _ => ()) (.of_forall fun _ => trivial)).congr
      (.of_forall fun _ => col_map ..) (.of_forall fun _ => col_map ..)

end Bank

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
