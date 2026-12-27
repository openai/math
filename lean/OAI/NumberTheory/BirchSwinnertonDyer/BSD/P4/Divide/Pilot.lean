module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Lane.Hardware
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Motor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Dye.Dye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.PrePost

/-!
# Single-prime test

The expensive assembly vanishes on any pin supported at a single
finite prime (possibly varying with index). Here and below such a pin
needs to be within the separating fee. We use a different assembly —
weighted, exponential-free — as auxiliary.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot
open scoped Cut

/-! ## The cancellation argument -/

section

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {X Y : Deck T C} {d : T}

private lemma dip_zero_of_append {ps qs} (l : Press ps qs)
    {b : Sat (X.slot ps) (Y.slot ps) d} (hb : b.append (Y.drop l) = 0) :
    dip l b = 0 :=
  dip_eq_of b l _ (by rw [hb]; ext; simp)

private lemma pilot [Fintype ι] {P : Panel ι T} (S : P.Split Y) {k : Cut T}
    (f : ∀ j, Sat (X.slot [P.leaf j]) (Y.slot [P.leaf j]) d)
    (g : ∀ j, Sat (Y.slot [P.leaf j]) (Y.slot [P.leaf j]) d)
    (u : ∀ j, Y.slot [P.leaf j] ⟶ Y.slot [P.leaf j])
    (b : Sat (X.slot [P.page]) (Y.slot [P.page]) (d + P.fee))
    (hb : dip .head (qs:=[P.page,k]) b = 0)
    (bends : ∀ j, dip (P.read j) b = ((f j).append (u j)).relax (le_add_of_nonneg_right P.fee.2))
    (e : Cut T) (off : Reg (Y.slot [P.page,k]) e)
    (c : Sat (Y.slot [P.page]) (Y.slot [P.page]) (d + e))
    (cends : ∀ j, (dip (P.read j) c).prepend (u j) = (g j).relax (le_add_of_nonneg_right e.2)) :
    dip .head (qs:=[P.page,k]) (S.assemble fun j => (f j).comp (g j)) = 0 := by
  have eq : d + P.fee + (d + e) = d + d + P.fee + e := by abel
  have h : d + d + P.fee ≤ d + P.fee + (d + e) := by
    rw [eq]; exact le_add_of_nonneg_right e.2
  suffices eqn : (S.assemble fun j => (f j).comp (g j)).relax h = b.comp c by
    apply Sat.relax_injective off h eq.le
    dsimp only
    rw [← dip_relax, eqn, dip_comp, hb, Sat.zero_comp]; rfl
  refine S.dip_ext _ _ (fun j => ?_)
  rw [dip_relax, S.dip_assemble, dip_comp, bends]
  have l := le_add_of_nonneg_right (a:=d) P.fee.2
  have r := le_add_of_nonneg_right (a:=d) e.2
  rw [show ((f j).append (u j)).relax l = ((f j).relax l).append (u j) from rfl,
    Sat.append_comp, cends, Sat.relax_comp _ _ l r]
  rfl

end

/-! ## Exact archimedean transport detecting the weighted vanishing -/

variable {C : Context} {W : WX C}

private lemma fog_zero (N : W.α → ℝ) (w v) (ps) (d) :
    fog N (0 : Sat ((sky W w).slot ps) ((sky W v).slot ps) d) = 0 :=
  Sat.ext fun _ _ _ => ((Functor.whiskeringRight _ _ _).obj (W.changeMist N)).map_zero ..

private lemma fog_append {w v ps d} (N : W.α → ℝ)
    (f : Sat ((sky W w).slot ps) ((sky W v).slot ps) d) (u : (sky W v).slot ps ⟶ (sky W v).slot ps) :
    fog N (f.append u) = (fog N f).append ((W.shMist N).map u) :=
  Sat.ext fun _ _ _ => ((Functor.whiskeringRight _ _ _).obj (W.changeMist N)).map_comp ..

@[expose] public def Money.Pinned {α : Type} {u : α → ℝ} (a : Money u) (q : α → Nat.Primes) : Prop :=
  ∀ i v, a.fee i v ≠ 0 → v = fin (q i)

namespace Lane

variable {ι : Type} [Fintype ι] (m : Lane W) (h : Pattern W.b.u ι)

variable {w : W.α → Wrd W.I} {k : Cut W.T} {a : Money W.b.u} {q : W.α → Nat.Primes}

private lemma duration (hk : k = pay m.x a) (pin : a.Pinned q) (s : W.Probe) :
    ∃ r, Sonar.cut s k = STw.ordPin s.p m.x (WKey.duration (fin (q s.i)) r) := by
  refine ⟨⟨_,a.nonneg s.i (fin (q s.i))⟩,?_⟩
  rw [hk, sensor_pin]
  refine congrArg _ (Subtype.ext ?_)
  change a.cut.val s.i = _ • Pole.atBase _
  rw [Money.cut_val, ← Pole.uniform_single]
  congr 1
  ext v
  by_cases e : v = fin (q s.i)
  · simp [e]
  · simpa [Finsupp.single_eq_of_ne e] using not_ne_iff.mp (mt (pin s.i v) e)

public abbrev cargo := pack m.x h.a
public abbrev port := pack m.y h.b

variable (w) (t : ι → Bool) (z : ι → Cut W.P)

private abbrev load (j : ι) : ∀ i, WOp (m.cargo h w i) (m.port h w i) :=
  m.swing h.a h.b w (h.p j) (t j) (z j)

variable (hw : ∀ j, W.station.Has [(m.panel h).leaf j] (m.rate h).val (m.load h w t z j))

private lemma silent (hk : k = pay m.x a) (pin : a.Pinned q) (fee : k ≤ (m.panel h).fee)
    (s : W.Probe) (ne : q s.i ≠ s.p) (B : (m.sensor h s).Split (Sonar.ping s (m.port h w))) :
    B.Null (Sonar.cut s k) (fun j => h.power q j s.i) (Sonar.readout hw s) := by
  obtain ⟨r,hr⟩ := m.duration hk pin s
  have d : Dye.Aligned (q s.i) (fun j => strip (h.p j) s.i) (fun j => h.shift q j s.i) :=
    fun j l _ _ hu hv => h.together q j l s.i (Seam.mem_times hu) (Seam.mem_times hv)
  refine d.null ne m.ne.symm ?_ (funext (m.sensor_leaf h s)) ?_ hr
    (OrderHomClass.mono (Sonar.cut s) fee)
    (w:=w s.i) (b:=h.b s.i) (a:=h.a s.i) (t:=t) (U:=fun j => (z j).val s.i)
    (fun j => (hw j).admits s)
    (Sonar.cut s (m.rate h)).property
    (fun j => OrderHomClass.mono (STw.ofTT s.p) ((hw j).cost s.i)) B
  · rw [← h.strip_total]
    exact m.sensor_edge s _
  · rw [← h.strip_total]
    exact h.short_total.compact _

/-- Transport on one leaf. -/
public abbrev haul (j : ι) :
    Oar h.N (m.cargo h w) (m.port h w) [(m.panel h).leaf j] (m.rate h).val :=
  m.cross h.a h.b w (h.p j) (t j) (z j) (m.rate h).val h.N

include hw in
private lemma tinted (hk : k = pay m.x a) (pin : a.Pinned q) (fee : k ≤ (m.panel h).fee) :
    ∃ b : Oar h.N (m.cargo h w) (m.port h w)
        [(m.panel h).page] ((m.rate h).val + (m.panel h).fee),
      dip .head (qs:=[(m.panel h).page,k]) b = 0 ∧
      ∀ j, dip ((m.panel h).read j) b =
        ((m.haul h w t z j).append (m.weight h q _ j)).relax
          (le_add_of_nonneg_right (m.panel h).fee.2) := by
  have hx : W.Valid (m.cargo h w) := (hw h.last).src.valid
  have hy : W.Valid (m.port h w) := (hw h.last).tgt.valid
  obtain ⟨A⟩ := m.split h hy (.clear _)
  let H : (m.panel h).Split (earth W (m.port h w)) := (m.split h hy (.rat _)).some
  have zero := Sonar.vanishing m.light (m.page_slot h hx) (m.page_slot h hy)
    (m.pin_slot h hy hk) A H hw (h.power q) (h.power_bound q) (fun i => by
      obtain ⟨p,hp⟩ := exists_ne (q i)
      exact ⟨p,fun _ => ⟨(m.split_probe h _ hy).some,m.silent h w t z hw hk pin fee _ hp.symm _⟩⟩)
  refine ⟨fog h.N _, (dip_fog _ _ _).trans
    ((congrArg (fog h.N) (dip_zero_of_append .head zero)).trans (fog_zero ..)), fun j => ?_⟩
  rw [dip_fog, Panel.Split.dip_assemble]
  exact congrArg (Sat.relax · (le_add_of_nonneg_right (m.panel h).fee.2)) (fog_append ..)

public theorem test_pin
    (hv : W.Valid w)
    (tickets : ∀ j, m.Ticket h.a h.b (h.p j) (t j) (z j) (m.rate h).val)
    (S : (m.panel h).Split (sea W h.N (m.port h w)))
    (g : ∀ j, Oar h.N (m.port h w) (m.port h w) [(m.panel h).leaf j] (m.rate h).val)
    (hg : ∀ j, m.Engine h j (g j))
    (hk : k = pay m.x a) (pin : a.Pinned q) (fee : k ≤ (m.panel h).fee) :
    dip .head (qs:=[(m.panel h).page,k])
      (S.assemble fun j => (m.haul h w t z j).comp (g j)) = 0 := by
  have hy : W.Valid (m.port h w) := valid_pack m.light _ h.hb hv
  obtain ⟨b,hb,hends⟩ := m.tinted h w t z (fun j => ((tickets j).works hv).has) hk pin fee
  obtain ⟨c,hc⟩ := m.engine_off h q hy
  refine pilot S _ g (m.weight h q _) b hb hends (m.extra h q)
    (m.pin_off h hy hk ?_) c (fun j => hc j _ (hg j))
  intro i v
  exact or_iff_not_imp_left.mpr fun u => pin i v u ▸ h.off_fee q i

end Lane
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
