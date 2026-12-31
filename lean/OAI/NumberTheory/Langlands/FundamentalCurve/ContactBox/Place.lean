module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit.CircuitMap
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Placing racks (padding and transport)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Stage TimeGroup Finset

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I J N : Type}

@[simp] lemma Light.mass_right (A : Light K) (z) : (A.right z).mass = A.mass :=
  A.pr.mass_right z

structure Tray.Route (T : Tray K I) (U : Tray K J) (f : I ↪ J) (a : I → TimeGroup K) where
  g : T.C ↪ U.C
  cartridge (c) : U.v.label (g c) = T.v.label c
  step : T.D → U.D
  chip (d) : U.c (step d) = g (T.c d)
  fresh (e) : e ∉ Set.range step → U.c e ∉ Set.range g
  src (d) : U.deck.i (step d) = f (T.deck.i d)
  tgt (d) : U.deck.j (step d) = f (T.deck.j d)
  entry (d) : U.deck.A (step d) = (T.deck.A d).right (a (T.deck.i d))
  exit (d) : U.deck.F (step d) = (T.deck.F d).right (a (T.deck.j d))

variable {T : Tray K I} {U : Tray K J}
  {w : Shape I} {u : Shape J} {f : I ↪ J} {a : I → TimeGroup K}

namespace Rack

structure Placement (R : Rack T w) (R' : Rack U u) (r : T.Route U f a)
    extends R.toStage.Pad R'.toStage f r.g a where
  built (x) : R'.Built (Set.range f) (Set.range r.g) (map x)

namespace Placement

variable {R : Rack T w} {R' : Rack U u} {r : T.Route U f a}

def make (h : R.Small) (p : R.toStage.Pad R'.toStage f r.g a) :
    Placement R R' r where
  __ := p
  built x := by
    induction h x with
    | bot => rw [map_bot]; exact .bot
    | top => rw [map_top]; exact .top
    | inf _ _ ih k => rw [map_inf]; exact ih.inf k
    | sup _ _ ih k => rw [map_sup]; exact ih.sup k
    | @lit k _ =>
      rw [p.lit]; apply Built.lit
      cases k
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
      · exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

variable (p : Placement R R' r)

lemma pads : R.circuit.Pads R'.circuit p.map r.step where
  entry_A d := by
    change _ = R'.packet _ _ _
    rw [r.src,r.chip,r.entry]
    exact p.lit (.packet ..)
  entry_K d := by
    change _ = R'.rail _ _ _
    rw [r.chip,r.entry,Light.mass_right]
    exact p.lit (.rail ..)
  ret_A d := by
    change _ = R'.rail _ _ _
    rw [r.chip,r.exit,Light.mass_right]
    exact p.lit (.rail ..)
  ret_K d := by
    change _ = R'.packet _ _ _
    rw [r.tgt,r.chip,r.exit]
    exact p.lit (.packet ..)
  splits e he x := R'.splits (r.fresh _ he) (p.built x)

def lift : BoundedLatticeHom R.Out R'.Out := p.pads.lift

lemma axis (i t) : p.lift (R.ax i t) = R'.ax (f i) (scale (a i)*t) := by
  ext
  refine (p.pads.lift_atCut (x := R.axis i t) (R.axis_clean _ _).fixed).trans ?_
  exact congrArg (_ ⊓ ·) (p.lit (.axis i t))

lemma img (d x) :
    p.lift ((R.test d).img x) = (R'.test (r.step d)).img (p.lift x) :=
  p.pads.img d x

lemma lift_val (x) : (p.lift x).val =
    R'.circuit.dom (Circuit.fresh r.step) ⊓ p.map x.val :=
  p.pads.val x

lemma lift_inf (x) : (p.lift x).val = R'.circuit.sys.dom ⊓ p.map x.val := by
  refine le_antisymm (le_inf (System.Stable.le_dom _) ?_) ?_
  · rw [p.lift_val]; exact inf_le_right
  · rw [p.lift_val]; exact inf_le_inf_right _ (R'.circuit.dom_le _)

lemma spare_built {c : U.C} (hc : c ∉ Set.range U.c) (hout : c ∉ Set.range r.g)
    (x) :
    R'.Built Set.univ ({c} : Set _)ᶜ (p.lift x).val := by
  rw [p.lift_val]
  exact (R'.built_dom (t := ({c} : Set _)ᶜ) _ (fun e _ he => hc ⟨e,he⟩)).inf
    ((p.built _).mono (Set.subset_univ _) (Set.subset_compl_singleton_iff.mpr hout))

private lemma outside {s t} (ds : Disjoint (Set.range f) s)
    (dt : Disjoint (Set.range r.g) t) {y} (hy : R'.Built s t y) (x) :
    rk ((p.lift x).val ⊓ y) =
      rk x * rk (R'.circuit.dom (Circuit.fresh r.step) ⊓ y) := by
  rw [p.lift_val, inf_comm _ (p.map _), inf_assoc, ← System.rk_val x, ← p.rank]
  refine R'.basic.product ds disjoint_compl_right (p.built _) (Built.inf
    (R'.built_dom _ ?_) (hy.mono le_rfl (fun _ ht hc => Set.disjoint_left.mp dt hc ht)))
  exact fun _ hd => r.fresh _ (Circuit.mem_fresh.mp hd)

lemma outside_frac {s t} (ds : Disjoint (Set.range f) s)
    (dt : Disjoint (Set.range r.g) t) {y} (hy : R'.Built s t y) (x) :
    rk ((p.lift x).val ⊓ y) =
      rk x / T.rate * rk (R'.circuit.sys.dom ⊓ y) := by
  have e := p.outside ds dt hy ⊤
  rw [R.rate,map_top,System.val_top] at e
  rw [p.outside ds dt hy, e, ← mul_assoc, div_mul_cancel₀ _ T.rate_pos.ne']

lemma rk_lift (x) : rk (p.lift x) / U.rate = rk x / T.rate := by
  rw [div_eq_iff U.rate_pos.ne']
  simpa only [inf_top_eq,System.rk_val,
    show rk R'.circuit.sys.dom = U.rate from R'.rate] using
    p.outside_frac (Set.disjoint_empty _) (Set.disjoint_empty _) .top x

lemma product {V : Tray K N} {v : Shape N} {g : N ↪ J} {b : N → TimeGroup K}
    {t : V.Route U g b} {R₂ : Rack V v} (q : Placement R₂ R' t)
    (df : Disjoint (Set.range f) (Set.range g))
    (dg : Disjoint (Set.range r.g) (Set.range t.g)) (x y) :
    rk (p.lift x ⊓ q.lift y) / U.rate =
      rk x / T.rate * (rk y / V.rate) := by
  rw [← System.rk_val, System.val_inf,q.lift_inf, ← inf_assoc,
    inf_eq_left.mpr (System.Stable.le_dom _), p.outside_frac df dg (q.built _),
    ← q.lift_inf,System.rk_val,mul_div_assoc,q.rk_lift]

end Placement
end Rack

/-- Any compatible request can be served by the engine. -/
def Engine.place [SecondCountableTopology K] [Fintype I] [Fintype J] {S : Site K}
    (E : Engine S) (r : T.Route U f a) (ha : ∀ i, a i ∈ S.D)
    (hw : ∀ i, u (f i) = scale (a i) * w i) :
    (E.rack T w).Placement (E.rack U u) r :=
  .make (E.small w T.v) (E.pad _ _ _ _ _ _ _ ha hw r.cartridge).some

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
