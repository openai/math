module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Circuit.Spare
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Place

/-!
# Measurements under coefficient widening
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    {I : Type} {T U : Tray K I}
    {w : Shape I}

open Stage Circuit

structure Escalator (R : Rack T w) (R' : Rack U w) (r : T.Route U (.refl _) 1)
    extends R.toStage.Pad R'.toStage (.refl _) r.g 1 where
  free (x) {y} (hy : R'.Built ∅ (Set.range r.g)ᶜ y) :
    rk (y ⊓ map x) = rk y * rk x

namespace Escalator

variable {R : Rack T w} {R' : Rack U w} {r : T.Route U (.refl _) 1}
    (p : Escalator R R' r)

local notation "t" => fresh r.step

lemma ret (i) : p.map (R.circuit.pair i).ret.A = (R'.circuit.pair (r.step i)).ret.A := by
  change _ = R'.rail _ _ _
  rw [r.chip,r.exit,Light.mass_right]; exact p.lit (.rail ..)

private lemma projection {a b} (ha : p.map (Proj.A a) = Proj.A b)
    (hk : p.map a.K = b.K) :
    End.Lifts p.map.toLatticeHom a.op b.op := by
  apply Proj.lifts <;> simp [ha,hk]

lemma lifts (i) :
    End.Lifts p.map.toLatticeHom (R.circuit.pair i).op (R'.circuit.pair (r.step i)).op := by
  refine (p.projection (p.ret i) ?_).mul (p.projection ?_ ?_)
  · change _ = R'.packet _ _ _
    rw [r.tgt,r.chip,r.exit]; exact p.lit (.packet ..)
  · change _ = R'.packet _ _ _
    rw [r.src,r.chip,r.entry]; exact p.lit (.packet ..)
  · change _ = R'.rail _ _ _
    rw [r.chip,r.entry,Light.mass_right]; exact p.lit (.rail ..)

lemma maps_img (i x) :
    p.map ((R.circuit.pair i).op.img x) = (R'.circuit.pair (r.step i)).op.img (p.map x) := by
  simpa using p.lifts i x

lemma maps_pre (i x) :
    p.map ((R.circuit.pair i).op.pre x) = (R'.circuit.pair (r.step i)).op.pre (p.map x) := by
  have g (x y) : gap (p.map x) (p.map y) = 1 * gap x y := by
    rw [one_mul,gap,← map_inf,p.rank,p.rank]; rfl
  simpa using (p.lifts i).pre _ g x

open Finset

lemma old_dom [DecidableEq U.D] (s) :
    p.map (R.circuit.dom s) = R'.circuit.dom (s.image r.step) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => rw [dom_insert,map_inf,p.ret,ih,image_insert,dom_insert]

lemma closure :
    R'.circuit.sys.dom = R'.circuit.dom t ⊓ p.map R.circuit.sys.dom := by
  classical
  change _ = _ ⊓ p.map (R.circuit.dom univ)
  rw [p.old_dom]
  refine le_antisymm (le_inf (dom_le ..) (dom_le ..)) (le_domain _ |>.mpr fun i => ?_)
  by_cases h : i ∈ Set.range r.step
  · obtain ⟨j,rfl⟩ := h
    exact inf_le_right.trans (R'.circuit.le_dom.mp le_rfl _ (mem_image_of_mem _ (mem_univ j)))
  · exact inf_le_left.trans (R'.circuit.le_dom.mp le_rfl _ (mem_fresh.mpr h))

lemma dom_spare : R'.circuit.Spare t (p.map R.circuit.sys.dom) := by
  classical
  change R'.circuit.Spare t (p.map (R.circuit.dom univ))
  rw [p.old_dom]; exact R'.circuit.spare_dom _ _

lemma keep (i) : r.step i ∉ t :=
  fun h => mem_fresh.mp h ⟨i,rfl⟩

structure Match (x : R.Out) (y : R'.Out) : Prop where
  ok : R'.circuit.Spare t (p.map x.val)
  val : y.val = R'.circuit.dom t ⊓ p.map x.val

lemma bot : p.Match ⊥ ⊥ :=
  ⟨by rw [System.val_bot,map_bot]; exact fun _ _ => End.fix_bot _, by simp⟩

lemma top : p.Match ⊤ ⊤ := ⟨p.dom_spare,p.closure⟩

lemma cut {x y} (hx : R.circuit.Clean x) (hy : R'.circuit.Clean y) (eq : p.map x = y) :
    p.Match hx.cut hy.cut where
  ok := by
    rw [Clean.cut,System.val_atCut,map_inf,eq]
    exact p.dom_spare.inf (fun i _ => (hy i).2)
  val := by
    simp only [Clean.cut,System.val_atCut,map_inf,eq]
    rw [p.closure,inf_assoc]

variable {p} {x x' : R.Out} {y y' : R'.Out}

protected lemma Match.inf (h : p.Match x y) (h' : p.Match x' y') :
    p.Match (x ⊓ x') (y ⊓ y') where
  ok := by rw [System.val_inf,map_inf]; exact h.ok.inf h'.ok
  val := by
    rw [System.val_inf,System.val_inf,map_inf,h.val,h'.val,inf_inf_inf_comm,inf_idem]

protected lemma Match.sup (h : p.Match x y) (h' : p.Match x' y') :
    p.Match (x ⊔ x') (y ⊔ y') where
  ok := by rw [System.val_sup,map_sup]; exact h.ok.sup h'.ok
  val := by
    rw [System.val_sup,System.val_sup,map_sup,h.val,h'.val,dom_inf_sup _ _ h.ok h'.ok]

lemma Match.img (h : p.Match x y) (i) :
    p.Match ((R.test i).img x) ((R'.test (r.step i)).img y) := by
  constructor
  · change R'.circuit.Spare t (p.map ((R.circuit.pair i).op.img x.val))
    rw [p.maps_img]
    exact h.ok.img (keep i)
  · change (R'.circuit.pair _).op.img y.val =
      _ ⊓ p.map ((R.circuit.pair i).op.img x.val)
    rw [p.maps_img,h.val,h.ok.dom_img (keep i)]

lemma Match.pre (h : p.Match x y) (i) :
    p.Match ((R.test i).pre x) ((R'.test (r.step i)).pre y) := by
  constructor
  · change R'.circuit.Spare t (p.map (R.circuit.sys.dom ⊓ (R.circuit.pair i).op.pre x.val))
    rw [map_inf,p.maps_pre]
    exact p.dom_spare.inf (h.ok.pre (keep i))
  · change R'.circuit.sys.dom ⊓ (R'.circuit.pair _).op.pre y.val =
      _ ⊓ p.map (_ ⊓ (R.circuit.pair i).op.pre x.val)
    have k : R'.circuit.sys.dom ≤ (R'.circuit.pair (r.step i)).op.pre (R'.circuit.dom t) :=
      (dom_le ..).trans (((R'.circuit.pair _).op.gc ..).mp (fix_dom ..))
    rw [h.val,End.pre_inf,map_inf,p.maps_pre, ← inf_assoc,inf_eq_left.mpr k,
      p.closure, inf_assoc]

lemma Match.scale (h : p.Match x y) : rk y = rk (R'.circuit.dom t) * rk x := by
  rw [← System.rk_val y,h.val]
  exact p.free _ (R'.built_dom _ (fun _ hj => r.fresh _ (mem_fresh.mp hj)))

lemma Match.rate (h : p.Match x y) : rk x / T.rate = rk y / U.rate := by
  apply (div_eq_div_iff T.rate_pos.ne' U.rate_pos.ne').mpr
  rw [← R'.rate, p.top.scale,h.scale,R.rate]
  ring

end Escalator
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Rack
