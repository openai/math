module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Ply
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBandRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Detection by clipping

On a short venue, the arithmetic sharp sector read in the test
equals the match event. Also when extended via a spectator,
even if that side carries coefficients. The row at each spectator
index separately intertwines the mask with the small-side
arithmetic action: known locally by clipping both sides; hence
globally by slab rank (only needed on the small side).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P3.Stars P4 SharedCat Time

variable {s : Setting} {S T : Venue s.k}

namespace Venue

lemma badge_refines {p : Stamp} (h : (S.book p).Restrict (T.book p)) (e : S.n = T.n) :
    (S.badge p).dress.cell.Refines (T.badge p).dress.cell := by
  change (((S.book p).wire s.C).cellB s.v (0:ℤ) S.rim).Refines
    (((T.book p).wire s.C).cellB s.v (0:ℤ) T.rim)
  rw [show S.rim = T.rim by simp [rim,e]]
  exact (h.refines (S.book_valid p) (T.book_valid p)).cellB _ _ _

lemma sharp_over (p : Stamp) (h : S.Calm) (σ) :
    s.Over S.face ((S.sharp p h).cut σ) :=
  fun _ _ => s.C.inBlock_mono (S.badge p).support.le
    ((S.book_valid p).bandPrism_over h (0:ℤ) S.rim σ _ _)

private lemma clip (S : Venue s.k) (p : Stamp) (x ε) :
    (S.book p).Clip ((S.lens x ε).book p) (ball S.face x (ε/4)) :=
  (S.book p).clip_focus S.face x ε

private lemma sharp_lens (p : Stamp) (h : S.Calm) (x ε) :
    ∃ b, (S.badge p).res ((S.lens x ε).badge p) ≫ b =
      (S.sharp p h).cut (ball S.face x (ε/4)) := by
  have g := S.clip p x ε
  refine ⟨_, (congrArg (· ≫ _) (g.restrict.res_app
    (S.book_valid p) ((S.lens x ε).book_valid p) s.v (0:ℤ) S.rim).symm).trans
      ((S.book_valid p).trim_bandUnclip ((S.lens x ε).book_valid p) h (0:ℤ) S.rim g)⟩

private abbrev seen (p : Stamp) (h : S.Calm) : SectorProj S.face (S.badge p).metal where
  cut σ := s.peek ((S.sharp p h).cut σ)
  empty := by rw [(S.sharp p h).empty,Setting.peek_zero]
  univ := by rw [(S.sharp p h).univ,Setting.peek_id]
  inter a b := by rw [(S.sharp p h).inter a b,Setting.peek_comp]
  compl a := by rw [(S.sharp p h).compl a,Setting.peek_sub]

private lemma seen_tight (p : Stamp) (h : S.Calm) : (seen p h).Tight := by
  refine (seen p h).tight_ribbon (x := S.book p) ?_ (S.book_valid p).arithmetic
  intro σ a b
  change s.peek _ = 0
  rw [(S.book_valid p).bandPrism_supported h (0:ℤ) S.rim a b,s.peek_zero]

open Filter Topology in
private lemma seen_free (p : Stamp) (h : S.Calm) : (seen p h).Free := by
  intro X i hi j hj ne a f u
  by_contra n
  have t := (S.book_valid p).bandPrism_thin h (0:ℤ) S.rim hi hj ne a
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,b,l⟩ := (pos.and (t.eventually_lt_const ((rk_pos f).mpr n))).exists
  have k := rk_comp_le_right f ((seen p h).cut (slab i j a ε))
  rw [u ε b] at k
  have r := s.visa.rank (s.cash.map ((S.sharp p h).cut (slab i j a ε)))
  exact (k.trans_eq r).not_gt l

private abbrev listenCut {Z : s.E} (S : Venue s.k) (m : MCut s.k.Sky Z) :
    SectorProj S.face Z where
  cut σ := m.cut (S.listen ⁻¹' σ)
  empty := m.empty
  univ := m.univ
  inter a b := m.inter (S.on_listen a).meas (S.on_listen b).meas
  compl a := by
    rw [Set.preimage_compl,Set.preimage_univ,m.univ,m.compl (S.on_listen a).meas]

private lemma fullLens (h : S.Calm) (x) {r} (hr : 0 < r) :
    s.k.matchesOf (S.lens x r).toAster ⊆
      S.listen ⁻¹' ball S.face x r := by
  rintro phase ⟨n,m⟩
  refine (h.read (m.of_le (S.shrink_lens x r).le) IsSector.ball).mpr ?_
  refine S.toAster.times_focus x Finset.Subset.rfl hr ?_
  exact fun i hi => ⟨(), m i hi⟩

private lemma recognition {Z : s.E} (p : Stamp) (h : S.Calm)
    (m : MCut s.k.Sky Z) (f : Z ⟶ (S.badge p).metal)
    (g : ∀ x ε, 0 < ε →
      m.cut (S.listen ⁻¹' ball S.face x ε) ≫
          f ≫ (S.badge p).give ((S.lens x ε).badge p) =
        f ≫ (S.badge p).give ((S.lens x ε).badge p))
    {σ} (a : IsSector S.face σ) :
    m.cut (S.listen ⁻¹' σ) ≫ f = f ≫ s.peek ((S.sharp p h).cut σ) := by
  refine (listenCut S m).locality _ (seen_tight p h) (@seen_free _ _ p h _)
    Finset.Subset.rfl Finset.Subset.rfl ?_ a
  intro x ε pos
  obtain ⟨b,e⟩ := sharp_lens p h x ε
  refine ⟨ε/4,by positivity,?_⟩
  change _ ≫ f ≫ s.peek _ = f ≫ s.peek _
  rw [← e,s.peek_comp,← Category.assoc f,← Category.assoc]
  exact congrArg (· ≫ s.peek b) (g x ε pos)

private lemma active_lens {Z Z' : Scene s} {q : Motif} (e : Z.Inc Z')
    (C : Blank Z q) (D : Blank Z' q)
    (h : S.Calm) (x) (ε) (pos : 0 < ε) (sub : S.face ⊆ Z.face)
    (match' : Z'.fair ⊆ s.k.matchesOf (S.lens x ε).toAster) :
    C.mask.cut (S.listen ⁻¹' ball S.face x ε) ≫ C.give D = C.give D := by
  have on := S.on_listen (show IsSector S.face (ball S.face x ε) from .ball)
  rw [e.mask C D (on.mono sub),
    D.supported.full on.meas (match'.trans (fullLens h x pos)),Category.comp_id]

/-- Detection of sharp sectors. -/
lemma peek_sharp (p : Stamp) (h : S.Calm) {σ} (a : IsSector S.face σ) :
    s.peek ((S.sharp p h).cut σ) = (S.badge p).mask.cut (S.listen ⁻¹' σ) := by
  rw [← Category.id_comp (s.peek _),← Category.comp_id ((S.badge p).mask.cut _)]
  refine (recognition p h _ _ (fun x ε pos => ?_) a).symm
  rw [Category.id_comp]
  exact active_lens (S.shrink_lens x ε).inc _ _ h _ _ pos Finset.Subset.rfl
    (matched (fun _ hi => (S.lens x ε).leaf_edge hi))

variable {Y : Ground s} {Z : Scene s} {q : Motif}
variable (p : Stamp) (B : Rim Y (p.mark S.root) q)
variable (e : S.scene.Joint Y Z) (C : Blank Z q)

abbrev ply (e : S.scene.Joint Y Z) : Ply B := ⟨_,_,e,S.badge p,C⟩

private lemma by_row (j : B.raw.shape) (h : S.Calm) {σ} (a : IsSector S.face σ) :
    C.mask.cut (S.listen ⁻¹' σ) ≫ s.peek ((ply p B C e).blot j) =
      s.peek ((ply p B C e).blot j) ≫ s.peek ((S.sharp p h).cut σ) := by
  refine recognition p h _ _ (fun x ε pos => ?_) a
  let T := S.lens x ε
  let e' := T.scene.joint_plus Y e.disjoint
  let D := Scene.pick _ q (B.fits e' (T.badge p))
  let t := ply p B C e
  let u := ply (S:=T) p B D e'
  have inc := (S.shrink_lens x ε).inc
  have move :
      s.peek (t.blot j) ≫ (S.badge p).give (T.badge p) =
      C.give D ≫ s.peek (u.blot j) := by
    change _ ≫ s.peek _ = s.peek (t.C.res u.C) ≫ _
    rw [← s.peek_comp,← s.peek_comp,t.res u inc
      (badge_refines (S.clip p x ε).restrict rfl)]
    exact congrArg s.peek (t.map_blot u (inc.over t.A u.A) j).symm
  rw [move,← Category.assoc,
    active_lens (inc.joint e e') C D h _ _ pos e.left (matched (joint_edges e'))]

/-- Detection with spectators. -/
lemma peek_exterior_sharp (h : S.Calm) {σ} (a : IsSector S.face σ) :
    let t := ply p B C e
    s.peek (t.map t ((S.sharp p h).cut σ)) = C.mask.cut (S.listen ⁻¹' σ) := by
  intro t
  rw [t.map_slices t (sharp_over p h σ),s.peek_sum]
  conv_rhs =>
    rw [← Category.comp_id (C.mask.cut _),← s.peek_id t.C.raw,← t.total,s.peek_sum,
      Preadditive.comp_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [s.peek_comp,s.peek_comp,s.peek_comp,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ s.peek (t.ink j)) (by_row p B e C j h a).symm

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
