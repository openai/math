module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack

/-!
# Overlap and gluing on a rack
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Stage Finset

section Menu
variable {I : Type} [Fintype I]

omit [Fintype I] in
private lemma map_meet {L L' : Type*} [Lattice L] [Lattice L'] [BoundedOrder L]
    [BoundedOrder L'] (f : LatticeHom L L') (a : I → L) (x : L) (s : Finset I) :
    f (s.inf a ⊓ x) = s.inf (f ∘ a) ⊓ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ _ ih => rw [inf_insert,inf_insert,inf_assoc,map_inf,ih,inf_assoc]; rfl

lemma map_base_lattice {L L' : Type*} [Lattice L] [Lattice L'] [BoundedOrder L]
    [BoundedOrder L'] (f : LatticeHom L L') (h : f ⊥ = ⊥)
    {a : I → ℝ → L} {b : I → ℝ → L'} (hb : ∀ i t, f (a i t) = b i t)
    (m : Menu I) (t : ℝ) :
    f (m.base a t) = m.base b t := by
  classical
  unfold Menu.base Menu.flag
  generalize (Finset.univ : Finset m.Bid) = s
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert _ _ _ ih =>
    rw [sup_insert,sup_insert,map_sup,ih,map_meet,hb]
    simp only [Function.comp_def,hb]
end Menu

namespace Rack

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] {S : Site K} {I : Type}
    {T : Tray K I} {w : Shape I} (R : Rack T w)

omit [SecondCountableTopology K] in
lemma val_word (l : List T.D) (x) :
    ((l.map R.test).prod.img x).val = R.run T.deck l x.val := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons,List.prod_cons,LocalLaw.RMap.mul_img]
    change (R.pair d).op.img _ = _
    rw [ih]; rfl

omit [SecondCountableTopology K] in
lemma menu_glue [Fintype I] (hg : R.Glue w T.v) (m : Menu I) (hw : m.w = w.size)
    (hz : m.z m.i = 1) {M} (hM : 0 ≤ M) {s t : Set I} (h : s ∩ t ⊆ {m.i})
    {l r} (hl : T.deck.On s l) (hr : T.deck.On t r) :
    m.Glue R.ax M (l.map R.test).prod.img (r.map R.test).prod.img := by
  have b (t) :
      (m.base R.ax t).val = m.base (fun i t => R.mask T.deck ⊓ R.axis i t) t :=
    map_base_lattice R.circuit.sys.incl rfl (a := R.ax) (fun _ _ => rfl) m t
  have c (l) (t) :
      (m.clip R.ax M (l.map R.test).prod.img t).val =
      m.clip (fun i t => R.mask T.deck ⊓ R.axis i t) M (R.run T.deck l) t := by
    rw [Menu.clip,System.val_sup,R.val_word,b,b]; rfl
  unfold Menu.Glue
  simp_rw [← System.gap_val, c, b]
  exact hg T.deck T.well m hw hz M hM s t h l r hl hr

lemma upper (h : R.Counts w T.v S) (d)
    (hd : T.deck.i d = T.deck.j d → Disjoint (tsupport (T.deck.A d)) (tsupport (T.deck.F d))) :
    rk ((R.test d).pre ⊥) / T.rate ≤
      S.query (T.deck.i d) (T.deck.j d) (T.deck.A d) (T.deck.F d) /
        (T.deck.A d).mass / w (T.deck.i d) := by
  classical
  let y := R.packet (T.deck.i d) (T.c d) (T.deck.A d)
  let z := R.packet (T.deck.j d) (T.c d) (T.deck.F d)
  let u : Finset T.D := univ.erase d
  have e : T.rate = T.weight d * ∏ d ∈ u, T.weight d :=
    (mul_prod_erase _ T.weight (mem_univ d)).symm
  rw [div_le_iff₀ T.rate_pos]
  calc
    _ ≤ rk (R.circuit.dom u ⊓ (y ⊓ z)) :=
      R.circuit.kernel_rank _ d (((R.test d).gc ..).mpr le_rfl) (notMem_erase _ _)
    _ = _ :=
      R.product_dom (t := {T.c d}) u
        (fun d hd => by simp [(mem_erase.mp hd).1])
        ((built_packet (Set.mem_univ _) (Set.mem_singleton _) _).inf
          (built_packet (Set.mem_univ _) (Set.mem_singleton _) _))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (h.upper _ _ _ _ _ (T.well.width d).le hd) (prod_pos fun _ _ => T.weight_pos _).le
    _ = _ := by rw [e,Tray.weight]; field_simp [(T.well.pos d).ne']

lemma self_kill (h : R.Counts w T.v S) (d) (he : T.deck.i d = T.deck.j d)
    {Y} (hd : (T.deck.A d).Clears (T.deck.F d) Y) (hy : Y.Away) :
    R.ax (T.deck.i d) (S.depth Y) ≤ (R.test d).pre ⊥ := by
  apply ((R.test d).gc ..).mp
  rw [← Circuit.Clean.bot_cut]
  refine (R.axis_clean _ _).slide _ d ?_
  change R.packet _ _ _ ⊓ _ ≤ R.packet _ _ _ ⊔ _
  rw [← he]
  exact (h.beam _ _ _ _ _ (T.fitA d) (T.fitF d) hy hd).trans le_sup_left

lemma spare_upper (h : R.Counts w T.v S) {c} (hc : c ∉ Set.range T.c)
    (i j) (A F : Light K) (hf : A.mass + F.mass ≤ T.v c)
    (hd : i = j → Disjoint (tsupport A) (tsupport F)) :
    rk (R.spare hc i A ⊓ R.spare hc j F) / T.rate ≤ S.query i j A F / T.v c / w i := by
  rw [spare,spare, ← Circuit.Clean.inf_cut, R.rk_cut _ (t := {c})
    (fun d he => hc ⟨d,he⟩)
    ((built_packet (Set.mem_univ _) (Set.mem_singleton _) _).inf
      (built_packet (Set.mem_univ _) (Set.mem_singleton _) _)),
    mul_div_cancel_left₀ _ T.rate_pos.ne']
  exact h.upper _ _ _ _ _ hf hd

lemma spare_self (h : R.Counts w T.v S) {c} (hc : c ∉ Set.range T.c)
    (i) (A F Y : Light K) (ha : A.mass ≤ T.v c) (hf : F.mass ≤ T.v c)
    (hy : Y.Away) (g : A.Clears F Y) :
    R.spare hc i A ⊓ R.ax i (S.depth Y) ≤ R.spare hc i F := by
  rw [spare,spare,ax, ← Circuit.Clean.inf_cut]
  exact Circuit.Clean.cut_mono _ _ (h.beam _ _ _ _ _ ha hf hy g)

end Rack

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
