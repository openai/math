module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Codex.Study
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Panel.Facets
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Board.Picture

/-!
# Picture from a panel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Studio Oven Function
open scoped Classical

namespace Codex.Study

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {S : Stage K} {B : Album S.nominal} {r : Codex B}
  {ℓ : ℕ} {J : Finset ℕ} (R : r.Study ℓ J)

variable (u : Tape R.C)

theorem size : (R.P.art u).B.Size r.P.seed where
  stone := r.P.wfull.stone
  finite := by
    have h := r.P.T.tendsto_length (fun _ => r.P.base)
    simp only [one_mul] at h
    have e : r.F.target.length r.P.seed = S.E.length r.P.base :=
      tendsto_nhds_unique h tendsto_const_nhds
    rw [e,r.P.scale.length]
    simp
  bound := (R.P.weight u).trans (by
    rw [← r.F.title_range]
    exact (r.F.target.length_range_of_injective _ r.F.title_injective).le)

variable (b : r.P.Kind) {s t : Finset ℕ}

abbrev slide := (R.lamp b).slide (baseColor u)

abbrev cell (k : Face J s) := (R.slide u b).obj s k

theorem fixed (k : Face J s) (x : R.cell u b k) :
    R.P.sector s (baseColor u) x.val.val = x.val.val :=
  congrArg Subtype.val (((R.lamp b).mem_piece ..).mp x.prop)

def pen (k : Face J s) : R.cell u b k →ₗ[r.F.target.R] (R.P.art u).X :=
  (R.P.facet u _ k.sub).comp ((R.lamp b).piece _ k (baseColor u)).subtype

theorem writes (k : Face J s) (x) :
    R.pen u b k x ∈ (R.P.art u).B.form (r.P.mode b) s := R.P.fits _ _ _ _

theorem faithful (k : Face J s) : Injective (R.pen u b k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext; apply Subtype.ext
  rw [← R.fixed]
  exact R.P.clear _ _ _ hx

theorem range (k : Face J s) :
    (R.pen u b k).range = (R.P.art u).B.form (r.P.mode b) s := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩; exact R.writes ..
  · intro y hy
    obtain ⟨x,h,e⟩ := R.P.cover _ _ k.sub hy
    exact ⟨⟨x, ((R.lamp b).mem_piece ..).mpr (Subtype.ext e)⟩, h⟩

theorem natural (i : s ⊆ t) (k l x) :
    R.pen u b l ((R.slide u b).arr i k l x) = R.pen u b k x :=
  (R.P.natural u (r.P.mode b) k.sub l.sub
    (x := x.val) (y := ((R.slide u b).arr i k l x).val) rfl).symm

theorem seat (k : Face J s) (x) :
    R.pen u b k x ∈ (R.P.art u).B.row s := by
  have h := R.writes u b k x
  cases b
  · exact h
  · exact (R.P.art u).D.part_mono Set.inter_subset_right h

variable [NeZero ℓ] {D : ShortFan r.P.h}

theorem lost (k : Face J s) (p : R.d.probe s u D) (x) :
    ((R.lamp b).display u).showAt s k D p x = 0 ↔ r.F.Hush D.val.test x.val.val :=
  ((R.lamp b).show_zero s k D p x).trans (R.see_zero b k D _ _)

def picture : (R.P.art u).B.Picture ((R.lamp b).display u) where
  paint _ k := R.pen u b k
  natural := R.natural u b
  faithful _ k := R.faithful _ _ k
  support _ k x := (R.P.art u).D.mem_part.mp (R.seat u b k x)
  fine s k n := by
    obtain ⟨t,h⟩ := R.P.fine u k ((R.P.art u).B.wide n)
    refine ⟨R.d.star k.ne u t,R.d.probe_star k.ne u t, ?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := h _ ((R.lost u b k _ x).mp hx)
    have vy : R.pen u b k x = y :=
      (R.P.art u).inj ((R.P.shoot u (r.P.mode b) k.sub x.val).trans e.symm)
    exact (Submodule.mem_comap).mpr (vy.symm ▸ hy)

theorem star (k : Face J s) (p : R.d.probe s u D) :
    (R.picture u b).StarBound s k D p := by
  obtain ⟨_,_,n,v⟩ := p
  apply (R.picture u b).star_down (q := R.d.probe_star k.ne u n) v
  obtain ⟨t,h⟩ := R.P.coarse u k n
  refine ⟨_,Finset.min'_mem s k.ne,t,fun i hi n x hx => ?_⟩
  apply (R.lost u b k _ x).mpr
  rw [← R.fixed]
  exact h i hi n _ (r.F.laurent x.val.prop) ⟨R.pen u b k x,hx,R.P.shoot _ _ _ _⟩

theorem calcLine (many : 2 ≤ J.card) :
    Easel.Calculation r.P.seed ((R.lamp b).lens.line u) := by
  cases b with
  | disk n =>
    exact (R.picture u (.disk n)).disk (fun _ k => R.range u (.disk n) k)
      (r.P.disk_loc n) _
  | laurent =>
    exact (R.picture u .laurent).laurent (fun _ k => (R.range u .laurent k).ge)
      (fun _ k _ => R.star u .laurent k) many (R.size u)

theorem profile (many : 2 ≤ J.card) :
    Easel.Profile r.P.seed (R.lamp b).lens.stage.whole J.card :=
  Lens.profile _ (fun _ => R.calcLine _ b many)

include R in
theorem disk [SysAPI] (n) (d : ℤ) (lo : 4 ≤ d) (hi : d + 1 < J.card) :
    (Block (r.P.disk n) J).Van d :=
  Lens.Decoder.van ⟨r.P.diskRelay n,r.P.disk_local n,_, (R.lamp (.disk n)).mosaic.clear⟩
    (R.profile _ (by omega)) d lo hi

include R in
theorem laurent [SysAPI] (d : ℤ) (lo : 4 ≤ d) (hi : d + 1 < J.card) :
    (Block r.P.native J).Van d :=
  Lens.Decoder.van ⟨r.P.relay,r.P.native_local,_, (R.lamp .laurent).mosaic.clear⟩
    (R.profile _ (by omega)) d lo hi

variable (U : ProfileInk R.H)

def flash (T : R.P.Timing U.pulse) :
    Press.Glint U (R.lamp .laurent).lens :=
  (R.lamp .laurent).glint U T.pulse T.turn (fun _ k _ p _ hit =>
    let ⟨X,q,g,c⟩ := R.tinted .laurent T.dips k p _ hit
    ⟨X,q,fun x h i hi j hj => g x h j hj i hi,c⟩)

variable {Y : Test}

omit [NeZero ℓ] in
theorem test_keeps (k : Face J s) (p : D.val.face = s)
    (q : Y ≤ D.val.test) (e : Y.face = s) (a x)
    (hx : r.P.testAt q (R.see .laurent k D p x) = 0) :
    r.P.testAt q (R.see .laurent k D p (R.e .laurent k a x)) = 0 := by
  subst e
  exact (R.black .laurent k p q rfl _).mpr
    (R.P.quiet k.sub ((R.black .laurent k p q rfl _).mp hx) a)

omit [NeZero ℓ] in
theorem test_noise (k : Face J s) (p : D.val.face = s)
    (q : Y ≤ D.val.test) (e : Y.face = s)
    {x} (hx : r.P.testAt q (R.see .laurent k D p x) = 0)
    {a} (ha : 0 ≤ a) (hy : x.val ∈ r.F.page s a) :
    x.val ∈ r.F.noise Y (r.F.spray Y.face a) := by
  subst e
  apply (r.noisy .laurent (R.can k rfl) x ha hy).mp
  exact (R.dip .laurent k p q rfl x).symm.trans hx

omit [NeZero ℓ] in
theorem witness (k : Face J s) (w) :
    ∃ y, (∀ D p, R.see .laurent k D p y = r.P.logo D w) ∧
      (R.e .laurent k (baseColor u) y = 0 → w = 0) := by
  have h : r.title w ∈ r.F.box ∅ 0 := r.F.title_range.le ⟨_,rfl⟩
  have g := r.F.folio_widen (Finset.empty_subset s)
    (r.F.box_le (m := .laurent) h)
  exact ⟨⟨_,g⟩,fun D p => Subtype.ext (r.first .laurent D.val.test (R.can k p) w
    (access .laurent p g)), fun z =>
      r.F.title_injective ((R.P.sector_title u k.sub h (congrArg Subtype.val z)).trans
        (map_zero _).symm)⟩

theorem lit (hl : R.P.Laned U.κ) :
    ∃ (u : Tape R.C) (i j : ℕ) (k : Face J {i,j}), i < j ∧ Press.Lit U ((R.lamp .laurent).display u) i j k := by
  obtain ⟨i,j,k,v,ij,h⟩ := hl
  refine ⟨v,i,j,k,ij,(R.lamp .laurent).lit U v i j k ?_ (R.witness v k)⟩
  intro c hc x fixed sep
  obtain ⟨a,ha,hx⟩ := r.F.pages x.prop
  have e : R.P.sector {i,j} (baseColor v) x.val = x.val := congrArg Subtype.val fixed
  apply Subtype.ext
  rw [← e]
  apply h c hc a (Mode.nn ha) _ hx
  intro n Y q f g
  refine R.test_noise k rfl q f ?_ (Mode.nn ha) hx
  apply sep (R.d.star k.ne v n) rfl Y q (R.d.probe_star ..)
  exact ⟨by simp [min_eq_left ij.le],g,R.test_keeps k rfl q f _⟩

theorem generates [SysAPI] (hl : R.P.Laned U.κ) (T : R.P.Timing U.pulse)
    (many : 4 < J.card) (ray : r.P.Ray J) (x : (Block r.P.native J).H 3) :
    ∃ f, packet.d f = 0 ∧ (Block r.P.native J).cls 3 (ray.eval 2 f) = x := by
  obtain ⟨v,i,j,k,ij,h⟩ := R.lit U hl
  exact (R.flash U T).generate ray (R.lamp .laurent).mosaic.clear
    (R.profile _ (by omega)) many ((R.flash U T).injective ray (R.picture v .laurent).vertex ij h) x

end Codex.Study
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
