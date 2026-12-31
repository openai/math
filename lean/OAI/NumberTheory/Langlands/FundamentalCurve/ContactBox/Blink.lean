module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Place

/-!
# The activated calculation (eye)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
  {I : Type}

section Ext
namespace Stage.Extension

variable {C : Type} {w : Shape I} {v : Magazine C}
    {X Y : Stage K I C} (e : X.Extension Y)

omit [Group K] [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] in
lemma built {s t y} (hy : Y.Built s t y) :
    ∃ x, X.Built s t x ∧ e.map x = y := by
  induction hy with
  | bot => exact ⟨_,.bot,map_bot _⟩
  | top => exact ⟨_,.top,map_top _⟩
  | lit hg => exact ⟨_,.lit hg,e.lit _⟩
  | inf _ _ p q =>
    obtain ⟨_,hx,rfl⟩ := p
    obtain ⟨_,hy,rfl⟩ := q
    exact ⟨_,hx.inf hy,map_inf ..⟩
  | sup _ _ p q =>
    obtain ⟨_,hx,rfl⟩ := p
    obtain ⟨_,hy,rfl⟩ := q
    exact ⟨_,hx.sup hy,map_sup ..⟩

include e in
lemma basic (h : X.Basic w v) : Y.Basic w v where
  zero := by rw [← map_bot e.map, e.rank, h.zero]
  one := by rw [← map_top e.map, e.rank, h.one]
  mono_axis i _ _ le := by
    rw [axis,axis, ← e.lit, ← e.lit]
    exact OrderHomClass.mono e.map (h.mono_axis _ le)
  rk_axis _ _ := by rw [axis, ← e.lit,e.rank]; exact h.rk_axis ..
  rk_rail _ _ _ ha le := by rw [rail, ← e.lit,e.rank]; exact h.rk_rail _ _ _ ha le
  rk_packet _ _ _ ha := by rw [packet, ← e.lit,e.rank]; exact h.rk_packet _ _ _ ha
  compl _ _ _ le _ := by
    rw [packet,rail, ← e.lit, ← e.lit]
    exact (h.compl _ _ _ le _).map e.map
  compl_rail _ _ _ ha hb he := by
    rw [rail,rail, ← e.lit, ← e.lit]
    exact (h.compl_rail _ _ _ ha hb he).map e.map
  mono_packet _ _ _ _ le hf := by
    rw [packet,packet, ← e.lit, ← e.lit]
    exact OrderHomClass.mono e.map (h.mono_packet _ _ le hf)
  product ds dt _ _ hx hy := by
    obtain ⟨_,hx',rfl⟩ := e.built hx
    obtain ⟨_,hy',rfl⟩ := e.built hy
    rw [← map_inf, e.rank,e.rank,e.rank,h.product ds dt hx' hy']
  shared _ _ _ ha _ hg := by
    rw [packet, ← e.lit, ← e.lit, ← map_inf,e.rank,e.rank,e.rank]
    exact h.shared _ _ _ ha _ hg

end Stage.Extension
end Ext

omit [CompactSpace K] in
@[simp] lemma Light.right_one (A : Light K) : A.right 1 = A := by ext; simp

def Tray.idRoute (T : Tray K I) : T.Route T (Function.Embedding.refl _) 1 where
  g := Function.Embedding.refl _
  cartridge _ := rfl
  step := id
  chip _ := rfl
  fresh e h := (h ⟨e,rfl⟩).elim
  src _ := rfl
  tgt _ := rfl
  entry _ := (Light.right_one _).symm
  exit _ := (Light.right_one _).symm

variable {S : Site K} {T : Tray K I} {w : Shape I}

namespace Rack

lemma Placement.spare {R R' : Rack T w} (p : R.Placement R' T.idRoute)
    {c} (hc : c ∉ Set.range T.c) (i A) :
    p.lift (R.spare hc i A) = R'.spare hc i A := by
  ext
  refine (p.pads.lift_atCut (R.packet_clean hc i A).fixed).trans ?_
  suffices p.map (R.packet i c A) = R'.packet i c A from congrArg (_ ⊓ ·) this
  simpa [Seed.byPad,Tray.idRoute] using p.lit (.packet i c A)

/-- Opened rack. -/
structure Opened (R : Rack T w) (S : Site K) (i j : I) where
  big : Rack T w
  via : R.Placement big T.idRoute
  eye : big.Eye w T.v S i j

namespace Opened

open Stage

variable {i j : I} {R : Rack T w} (o : R.Opened S i j)

lemma clean {F} (h : S.Covers (w i) (w j) F) :
    o.big.circuit.Clean (o.eye.slit F) := by
  have e (k c) (A : Light K) (ha : A.mass ≤ T.v c) p :
      (o.big.basic.proj k ha p).Splits (o.eye.slit F) := by
    apply Proj.splits_product _ o.big.basic.zero o.big.basic.one
    · rw [inf_comm,mul_comm]; exact o.eye.packet F h k c A ha
    · rw [inf_comm,mul_comm]; exact o.eye.free F h _ (built_rail (Set.mem_univ _) ..)
  exact fun d => ⟨e _ _ _ (T.fitA d) _, (Proj.flip_splits _).mpr (e _ _ _ (T.fitF d) _)⟩

variable {F G : Light K}

def cut (F) (h : S.Covers (w i) (w j) F) : o.big.Out := (o.clean h).cut

lemma rank (h : S.Covers (w i) (w j) F) :
    rk (o.cut F h) / T.rate = S.toll F / w i := by
  rw [div_eq_iff T.rate_pos.ne']
  change rk (o.big.circuit.dom Finset.univ ⊓ o.eye.slit F) = _
  rw [inf_comm, o.eye.free F h _ (o.big.built_dom _ (fun _ _ => Set.mem_univ _)),
    o.big.rk_dom, o.eye.rank F h]; rfl

lemma mono (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (le : S.On F G) :
    o.cut F hf ≤ o.cut G hg :=
  Circuit.Clean.cut_mono _ _ (o.eye.mono F G hf hg le)

lemma press (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G) {Y : Light K}
    (hy : Y.Away) (h : F.Clears G Y) (hd : w j ≤ S.depth Y) :
    o.cut F hf ≤ o.cut G hg :=
  Circuit.Clean.cut_mono _ _ (o.eye.press F G Y hf hg hy h hd)

lemma slide (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) (F+G))
    {d} (hi : T.deck.i d = i) (hj : T.deck.j d = j)
    (h : (T.deck.A d).Clears (T.deck.F d) G) :
    (o.big.test d).img (o.cut (F+G) hg) ≤ o.cut F hf := by
  subst i j
  exact Circuit.Clean.slide _ _ d
    (o.eye.slide _ _ _ _ _ (T.fitA d) (T.fitF d) hg h)

lemma reverse (hf : S.Covers (w i) (w j) F)
    {d} (hi : T.deck.i d = j) (hj : T.deck.j d = i)
    (h : (T.deck.A d).Clears (T.deck.F d) F.back) :
    (o.big.test d).img (o.cut F hf) ≤ ⊥ := by
  subst i j
  rw [← Circuit.Clean.bot_cut]
  exact Circuit.Clean.slide _ _ d ((o.eye.reverse _ _ _ _ (T.fitA d) (T.fitF d) hf h).trans le_sup_left)

lemma beam (hf : S.Covers (w i) (w j) F)
    {c} (hc : c ∉ Set.range T.c)
    {A B : Light K} (ha : A.mass ≤ T.v c) (hb : B.mass ≤ T.v c)
    (h : A.Clears B F) :
    o.big.spare hc i A ⊓ o.cut F hf ≤ o.big.spare hc j B := by
  rw [spare,spare,cut, ← Circuit.Clean.inf_cut]
  apply Circuit.Clean.cut_mono
  have z : o.eye.slit 0 = ⊥ := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [o.eye.rank _ (hf.smaller (fun z => F.nonneg z)),o.big.basic.zero,
      Site.toll_zero,zero_div]
  simpa [z] using o.eye.slide c A B F 0 ha hb (by simpa) h

end Opened
end Rack

lemma Engine.opened [SecondCountableTopology K] [Fintype I]
    (E : Engine S) (T : Tray K I) (w : Shape I) {i j : I} (ne : i ≠ j) :
    Nonempty ((E.rack T w).Opened S i j) := by
  obtain ⟨Y,⟨e⟩,⟨o⟩⟩ := E.eye w T.v i j ne
  refine ⟨⟨⟨Y,e.basic (E.basic _ _)⟩, .make (E.small _ _) ⟨e.map,e.rank,?_⟩,o⟩⟩
  intro g
  have h : g.byPad (Function.Embedding.refl _) T.idRoute.g 1 = g := by
    cases g <;> simp [Seed.byPad,Tray.idRoute]
  rw [h]
  exact e.lit g

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
