module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Hop
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Streak
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Blink
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Erode

/-!
# Rack housing slit candidates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I : Type} [Fintype I] {T : Tray K I}

open Stage

lemma Rack.Erosion.reflect {u w : Shape I} {D : u.Slice w}
    {R : Rack T u} {R' : Rack T w} (p : R.Erosion R' D) {x}
    (h : R'.circuit.Clean (p.map x)) : R.circuit.Clean x := by
  have e {a b} (m : End.Lifts p.map a b) (l : b.Fix (p.map x)) : a.Fix x := by
    have k : p.map (a.img x) ≤ p.map x := by
      rw [m]; exact sup_le (OrderHomClass.monotone _ bot_le) l
    have g := p.gaps (a.img x) x
    rw [gap_eq_zero.mpr k,mul_zero] at g
    exact gap_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left u.vol_pos.ne')
  exact fun d => ⟨e (p.maps.entry d) (h d).1,e (p.maps.ret d) (h d).2⟩

variable [SecondCountableTopology K] {S : Site K} {E : Engine S}

structure Vitrine (E : Engine S) (T : Tray K I) where
  rack w : Rack T w
  via w : (E.rack T w).Placement (rack w) T.idRoute
  ray w {i j : I} : i ≠ j → Light K → (rack w).L
  shine w {i j : I} (ne : i ≠ j) : (rack w).Stripe w T.v i j S (ray w ne)
  toll w {i j : I} (ne : i ≠ j) {F} (h : S.Covers (w i) (w j) F) :
    rk (ray w ne F) = S.toll F / w i
  hop {u w : Shape I} (D : u.Slice w) (a : D.a = 0) {j : I} (ne : D.i ≠ j) :
    (rack u).Hop (rack w).toStage D.i (u D.i) (w D.i) (ray u ne) (ray w ne)

namespace Vitrine

variable (Z : Vitrine E T) {u w : Shape I} {i j : I} (ne : i ≠ j) {F : Light K}

lemma clean_broad (h : S.Covers (w i) (w j) F) :
    (Z.rack w).circuit.Clean (Z.ray w ne F) := by
  have e (k c) (A : Light K) (ha : A.mass ≤ T.v c) p :
      ((Z.rack w).basic.proj k ha p).Splits (Z.ray w ne F) := by
    apply Proj.splits_product _ (Z.rack w).basic.zero (Z.rack w).basic.one
    · rw [inf_comm,mul_comm]; exact (Z.shine w ne).packet h k c A ha
    · rw [inf_comm,mul_comm]; exact (Z.shine w ne).free F (built_rail (Set.mem_univ _) ..)
  exact fun d => ⟨e _ _ _ (T.fitA d) _, (Proj.flip_splits _).mpr (e _ _ _ (T.fitF d) _)⟩

omit [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype I]
  [SecondCountableTopology K] in
include ne in
lemma wider (u : Shape I) :
    ∃ (w : Shape I) (D : u.Slice w), D.i = i ∧ D.a = 0 ∧ S.Covers (w i) (w j) F := by
  obtain ⟨s,h,k⟩ := ((S.eventually_covers (u j) F).and (Filter.eventually_ge_atTop (u i))).exists
  refine ⟨u.set i s ((u.pos _).trans_le k),
    ⟨i,0,u i,le_rfl,by simpa,sub_zero _,fun _ g => (u.set_other _ _ g).symm⟩,rfl,rfl,?_⟩
  rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm]

section

variable (D : u.Slice w) (a : D.a = 0) (e : D.i ≠ j)

def erode : (Z.rack u).Erosion (Z.rack w) D :=
  ⟨(Z.hop D a e).slice a⟩

lemma prefix_ray (F) :
    (Z.erode D a e).map (Z.ray u e F) =
      (Z.erode D a e).map ⊥ ⊔ (Z.ray w e F ⊓ (Z.erode D a e).map ⊤) := by
  let h := Z.hop D a e
  change h.lift _ = h.lift ⊥ ⊔ (_ ⊓ h.lift ⊤)
  rw [h.bot,bot_sup_eq]; exact h.beam F
end

lemma clean : (Z.rack u).circuit.Clean (Z.ray u ne F) := by
  obtain ⟨w,D,rfl,a,h⟩ := wider (S := S) (F := F) ne u
  apply (Z.erode D a ne).reflect
  rw [Z.prefix_ray]
  exact (Z.erode D a ne).clean_bot.sup
    ((Z.clean_broad ne h).inf (Z.erode D a ne).clean_top)

def cut (w : Shape I) (ne : i ≠ j) (F : Light K) : (Z.rack w).Out :=
  (Z.clean (F := F) ne).cut

lemma rank (h : S.Covers (w i) (w j) F) :
    rk (Z.cut w ne F) / T.rate = S.toll F / w i := by
  rw [div_eq_iff T.rate_pos.ne']
  change rk ((Z.rack w).circuit.dom Finset.univ ⊓ Z.ray w ne F) = _
  rw [inf_comm,(Z.shine w ne).free F ((Z.rack w).built_dom _ (fun _ _ => Set.mem_univ _)),
    (Z.rack w).rk_dom, Z.toll w ne h]; rfl

lemma mono {G} (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (le : F ≤ G) : Z.cut w ne F ≤ Z.cut w ne G :=
  Circuit.Clean.cut_mono _ _ ((Z.shine w ne).mono hf hg le)

lemma slide (hf : S.Covers (w i) (w j) F)
    {d} (hi : T.deck.i d = i) (hj : T.deck.j d = j)
    (h : (T.deck.A d).Clears (T.deck.F d) F) :
    ((Z.rack w).test d).img (Z.cut w ne F) ≤ ⊥ := by
  have e : Z.ray w ne 0 = ⊥ := by
    symm; apply eq_of_le_of_rk_ge bot_le
    rw [(Z.rack w).basic.zero,Z.toll w ne (hf.smaller (fun x => F.nonneg x)),
      Site.toll_zero,zero_div]
  subst i j
  rw [← Circuit.Clean.bot_cut]
  exact Circuit.Clean.slide _ _ d (e ▸
    (Z.shine w ne).slide _ _ _ _ (T.fitA d) (T.fitF d) hf h)

lemma prefix_cut (D : u.Slice w) (a : D.a = 0) (e : D.i ≠ j) (F) :
    (Z.erode D a e).lift (Z.cut u e F) =
      (Z.erode D a e).lift ⊥ ⊔ (Z.cut w e F ⊓ (Z.erode D a e).lift ⊤) :=
  (Z.erode D a e).cut (Z.clean e) (Z.clean e) (Z.prefix_ray D a e F)

end Vitrine
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
