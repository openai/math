module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Album.Recovery
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Kiosk
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Arc.Oar

/-!
# The Laurent discrepancy of linked data
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Arc
open Album

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} {J : Spine S}
variable {i j : ℕ} {X Y : Test}
variable {N : Level} {P : Finset VPlace} {B : ℝ} {M : Coef}

structure Ping (J : Spine S) (N : Level) (P : Finset VPlace) (B : ℝ) (M : Coef) where
  live : J.Live
  sc : Scene P B
  a : Dye M
  good : a.Good P
  inert : ∀ g ∈ N, ∀ x, a g x = x
  c : P → AbsGal ℚ → S.nominal.val M
  crossed v : Crossed a (c v)
  quiet (v : P) : Quiet a N B v (c v)
  y : ∀ i (v : P), (J.curve M (verte i)).L v
  warm i (v : P) : y i v ∈ J.lit M (verte i) v
  links : J.album.Links a B c (fun i => (J.album.curve M (Fan.vertex i).test).mkP P _ (y i))

namespace Ping

variable (p : Ping J N P B M)

lemma neutral {g h} (e : chip N g = chip N h) : p.a g = p.a h :=
  AddMonoidHom.ext fun x => by
    simpa [p.inert _ (QuotientGroup.eq.mp e)] using (p.good.mul g (g⁻¹*h) x).symm

structure Edge (X : Test) (i j : ℕ) : Prop where
  face : X.face = {i,j}
  root : X.root = i

lemma Edge.fst (h : Edge X i j) : X ≤ verte i :=
  ⟨(Fan.le_vertex ..).mpr (by simp [h.face]),fun _ _ _ _ => trivial⟩

lemma Edge.snd (h : Edge X i j) : X ≤ verte j :=
  ⟨(Fan.le_vertex ..).mpr (by simp [h.face]),fun _ _ _ _ => trivial⟩

lemma oarEdge (i j C w) : Edge (oar i j C w) i j := ⟨rfl,rfl⟩

variable (h : Edge X i j)

def whistle (v : P) (f : AbsGal ℚ → S.nominal.val M) :
    (J.album.curve M X).L v := by
  let _ := p; let _ := h
  exact J.album.showAt X v (fun φ => f (φ i * (φ j)⁻¹))

lemma whistle_at (v : P) {f} (t : IsLocallyConstant f) :
    J.album.Shows (fun φ => f (φ i * (φ j)⁻¹)) (p.whistle h v f) := by
  refine p.live.sky.loc _ _ _ ⟨⟨t.comp_continuous (by fun_prop),fun φ ψ e => ?_⟩,?_⟩
  · rw [e i (by simp [h.face]),e j (by simp [h.face])]
  · simp [mul_assoc]

lemma whistle_const (v : P) {f} (t : IsLocallyConstant f)
    (x) (m : ∀ φ ∈ X.labels, f (φ i * (φ j)⁻¹) = x) :
    p.whistle h v f = J.note M X v x :=
  (p.whistle_at h v t).unique p.live.op.toBasic (J.shows_note x m)

lemma whistle_res (k : Edge Y i j) (l : X ≤ Y) (v : P) {f} (t : IsLocallyConstant f) :
    (J.album.switch p.a l).loc v (p.whistle k v f) = p.whistle h v f := by
  rw [p.live.op.switch_same p.good.toAction l (by rw [h.root,k.root])]
  refine p.live.op.at_ext fun φ => (p.live.op.at_plain l (p.whistle_at k v t φ)).trans ?_
  change J.album.At _ ((J.thin M l).loc v (J.note M Y v _)) _
  rw [J.thinner_note]
  exact (p.whistle_at h v t φ).symm

def gap (v : P) : (J.album.curve M X).L v :=
  p.whistle h v (p.c v) +
    (J.album.switch p.a h.snd).loc v (p.y j v) -
    (J.album.switch p.a h.fst).loc v (p.y i v)

lemma gap_res (k : Edge Y i j) (l : X ≤ Y) (v : P) :
    (J.album.switch p.a l).loc v (p.gap k v) = p.gap h v := by
  have comp (Z) (m : Y ≤ Z) x :
      (J.album.switch p.a l).loc v ((J.album.switch p.a m).loc v x) =
        (J.album.switch p.a (l.trans m)).loc v x := by
    rw [p.live.op.switch_comp p.good.toAction l m]
    rfl
  erw [gap,map_sub,map_add,p.whistle_res h k l v (p.crossed v).lc,comp,comp]
  rfl

lemma thin_gap (k : Edge Y i j) (l : X ≤ Y) (v : P) :
    (J.thin M l).loc v (p.gap k v) = p.gap h v := by
  have r := p.gap_res h k l v
  rw [p.live.op.switch_same p.good.toAction l (by rw [h.root,k.root])] at r
  exact r

lemma gap_eq (v : P) (g)
    (gray : ∀ φ ∈ X.labels, chip N (φ i * (φ j)⁻¹) = chip N g) :
    p.gap h v = p.whistle h v (p.c v) +
      (J.album.plain M h.snd).loc v ((J.album.map (p.a g) _).loc v (p.y j v)) -
      (J.album.plain M h.fst).loc v (p.y i v) := by
  have s :
      (J.album.switch p.a h.snd).loc v (p.y j v) =
      (J.album.plain M h.snd).loc v ((J.album.map (p.a g) _).loc v (p.y j v)) := by
    erw [p.live.op.loc_cross]
    apply p.live.op.at_ext
    intro φ
    by_cases m : φ ∈ X.labels
    · have r := p.live.op.switch_at p.good.toAction h.snd φ v (p.y j v)
      rwa [h.root,show (verte j).root = j from rfl,p.neutral (gray φ m)] at r
    exact p.live.op.at_off m
  rw [gap,s,p.live.op.switch_same p.good.toAction _ h.root]

lemma warm_gap (ne : i ≠ j) (short : X.Short B) (v : P) (g)
    (gray : ∀ φ ∈ X.labels, chip N (φ i * (φ j)⁻¹) = chip N g) :
    p.gap h v ∈ J.lit M X v := by
  rw [p.gap_eq h v g gray]
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_
    (p.live.op.plain_tail M h.snd v 0 (.inr rfl)
      (p.live.op.map_tail (p.a g) _ v 0 (p.warm j v))))
    (p.live.op.plain_tail M h.fst v 0 (.inr rfl) (p.warm i v))
  rcases p.quiet v with through | ⟨one,q,e,b,zero⟩
  · rw [p.whistle_const h v (p.crossed v).lc (p.c v g)]
    · exact J.lit_note ..
    intro φ m
    have r := (p.crossed v).mul g (g⁻¹*(φ i * (φ j)⁻¹))
    simpa [through _ (QuotientGroup.eq.mp (gray φ m).symm)] using r
  have add (u t) : p.c v (u*t) = p.c v t + p.c v u := by
    rw [(p.crossed v).mul, show p.a u = AddMonoidHom.id M from AddMonoidHom.ext (one u),
      p.live.op.exact.id]
  have calm : Spine.Calm (p.c v) B v :=
    ⟨q,e.symm,b,fun τ m u t => by simp only [add,zero τ m,zero_add]⟩
  let f (φ : Labels) := p.c v (φ i * (φ j)⁻¹)
  suffices ∃ y ∈ J.lit M X v, J.album.Shows f y by
    obtain ⟨_,a,t⟩ := this
    rwa [(p.whistle_at h v (p.crossed v).lc).unique p.live.op.toBasic t]
  apply p.live.market.quiet (p.crossed v).lc p.sc.pos short calm
  intro Y a m
  by_cases l : Y.labels.Nonempty
  · obtain ⟨ψ,u⟩ := l
    refine ⟨f ψ,fun φ z => ?_⟩
    have id (φ) : f φ + p.c v (Y.hue j φ) = p.c v 1 := by
      simp [Test.hue,a.root,h.root,f,← add,mul_assoc]
    have k : j ∈ Y.leaves := by simp [a.root,a.face,Fan.leaves,h.face,h.root,ne.symm]
    exact add_right_cancel ((id φ).trans (by rw [m j k φ z ψ u,id]))
  exact ⟨0,fun _ z => (l ⟨_,z⟩).elim⟩

lemma regular (ne : i ≠ j) (short : X.Short B) (g)
    (gray : ∀ φ ∈ X.labels, chip N (φ i * (φ j)⁻¹) = chip N g) :
    ∃ z ∈ (J.fil M X).reg 0, ∀ v : P, (J.curve M X).ev v z = p.gap h v := by
  let T := X.toFan.test
  have k : Edge T i j := ⟨h.face,h.root⟩
  have l : X ≤ T := ⟨le_rfl,fun _ _ _ _ => trivial⟩
  have r := p.links i j ne _ short h.face h.root h.fst.1 h.snd.1
  erw [p.live.op.send_mk p.sc p.good short,p.live.op.send_mk p.sc p.good short,
      ← map_add, ← map_sub] at r
  obtain ⟨z,m,t⟩ : ∃ z ∈ (J.fil M T).mer P, ∀ v : P,
      (J.curve M T).ev v z = p.gap k v := Curve.mkP_zero.mp r
  have e (v : P) : (J.curve M X).ev v ((J.thin M l).glob z) = p.gap h v := by
    rw [← Curve.Hom.comm,t,p.thin_gap h]
  refine ⟨_,(J.fil M X).mem_reg.mpr (fun v => ?_),e⟩
  by_cases hv : v ∈ P
  · rw [show _ = p.gap h ⟨v,hv⟩ from e ⟨v,hv⟩]
    exact p.warm_gap h ne short ⟨v,hv⟩ _ gray
  rw [← Curve.Hom.comm]
  exact p.live.op.plain_tail M l v 0 (.inr rfl) ((J.fil M T).mem_mer.mp m v hv)

end Ping
end Arc
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
