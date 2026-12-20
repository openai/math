module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftLinear
/-!
# Compatibility with the logarithm

The discrepancy would be an additive natural map from faint UVE
points to vectors, zero on faint jets. But the arc connects zero to p
times any such point, and the discrepancy has derivative zero along it.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

namespace Lifting

variable (X : Lifting p) {Y : Base p} (H : Shell Y)
  {s : X.R →+* T} {t : Y.R →+* T}
  {s' : X.R →+* S} {t' : Y.R →+* S}

def Discrepancy (g : WTest p T) (f : Arrow X.base Y s t)
    (x : X.U.E.atPt s) (w : Y.M T) : Prop :=
  Faint (p : T) x ∧
  ∃ v, X.Log x v ∧ X.solE H g f x = H.vec g t (w + X.lin H g f v)

lemma exists_disc (g : WTest p T) (f : Arrow X.base Y s t)
    {x : X.U.E.atPt s} (h : Faint (p : T) x) :
    ∃ w, X.Discrepancy H g f x w := by
  obtain ⟨v,l⟩ := X.exists_log g h
  obtain ⟨u,hu⟩ := X.solE_faint H g f h
  exact ⟨u - X.lin H g f v,h,v,l,by rw [hu,sub_add_cancel]⟩

namespace Discrepancy

lemma zero (g : WTest p T) (f : Arrow X.base Y s t) : X.Discrepancy H g f 0 0 :=
  ⟨faint_zero _,0,.zero _,by simp⟩

variable {X H} {g : WTest p T} {f : Arrow X.base Y s t}
  {x y : X.U.E.atPt s} {w u : Y.M T}

lemma unique (hx : X.Discrepancy H g f x w) (hy : X.Discrepancy H g f x u) : w = u := by
  obtain ⟨-,v,l,e⟩ := hx
  obtain ⟨-,v',l',e'⟩ := hy
  obtain rfl := l.unique l' g
  exact add_right_cancel (H.vec_inj _ _ (e.symm.trans e'))

lemma add (hx : X.Discrepancy H g f x w) (hy : X.Discrepancy H g f y u) :
    X.Discrepancy H g f (x + y) (w + u) := by
  obtain ⟨h,v,l,e⟩ := hx
  obtain ⟨h',v',l',e'⟩ := hy
  exact ⟨h.add h',v+v',l.add l',
    by rw [map_add,e,e',← map_add,add_add_add_comm,map_add (X.lin ..)]⟩

lemma nsmul (hx : X.Discrepancy H g f x w) (n : ℕ) : X.Discrepancy H g f (n • x) (n • w) := by
  induction n with
  | zero => simpa using zero X H g f
  | succ _ ih => rw [succ_nsmul,succ_nsmul]; exact ih.add hx

lemma map (hx : X.Discrepancy H g f x w) (h : WTest p S)
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') :
    X.Discrepancy H h (f.bc φ hs ht) (X.U.E.mapPt φ hs x) (φ ∘ w) := by
  obtain ⟨fx,v,l,e⟩ := hx
  refine ⟨fx.map φ hs (map_natCast ..),_,l.map φ hs,?_⟩
  rw [← X.map_solE H g,e,Shell.map_vec,← X.map_lin H g]
  exact congrArg _ (funext fun _ => map_add ..)

lemma jet (v : X.M T) (h : ∀ i, (p : T) ∣ v i) :
    X.Discrepancy H g.dualNumber f.thick (X.coord.eBasis.jet s v) 0 := by
  refine ⟨(X.coord.eBasis.faint_jet_iff ..).mpr h,ep v,
    X.coord.eBasis.hasLog_jet p s v h,?_⟩
  rw [X.solE_jet H g,zero_add,X.lin_ep H g]
  choose b eb using h
  have : v = p • b := by funext i; rw [eb,Pi.smul_apply,nsmul_eq_mul]
  rw [this,map_nsmul,Shell.jet_p]

open TanBasis

lemma constant (hx : X.Discrepancy H g f x w)
    (δ : Derivation ℤ T T) (d : δ.Fixed (Sp.pt s))
    (hs : δ.edge.comp s = thickOver s)
    (ht : δ.edge.comp t = thickOver t)
    (e : f.bc δ.edge hs ht = f.thick) (i : Y.Idx) :
    δ (w i) = 0 := by
  have h := hx.map g.dualNumber δ.edge hs ht
  rw [e] at h
  have hj := jet (g := g) (H := H) (f := f) _
    (X.coord.eBasis.cLog_dvd_of_faint δ d hx.1)
  have hsum := hj.add (hx.map g.dualNumber (algebraMap T T[ε]) rfl rfl)
  rw [jet_cLog _ _ _ _ hs,sub_add_cancel,zero_add] at hsum
  exact congrArg TrivSqZeroExt.snd (congrFun (h.unique hsum) i)

lemma vanishes (hx : X.Discrepancy H g f x w) : w = 0 := by
  rcases g.regular with z | reg
  · rw [hx.1.eq_zero z] at hx
    exact hx.unique (.zero ..)
  obtain ⟨S,_,⟨a⟩⟩ := Arc.exists_arc X.prime (R := T) ⟨g.wc,reg⟩
  obtain ⟨y,hy,hl,hr⟩ := X.coord.eBasis.interpolate a (arcLiftable X.U) hx.1
  obtain ⟨v,hv⟩ := X.exists_disc H a.good.wTest (f.bc a.i rfl rfl) hy
  have c := hv.constant a.δ (fixed_base a s)
    (edge_base _ (fixed_base a s)) (edge_base _ (fixed_base a t)) (by
      rw [Arrow.thick,Arrow.bc_bc,Arrow.bc_bc]
      apply Arrow.bc_congr
      exact edge_base _ (fixed_base a (.id T)))
  have e : a.right ∘ v = a.left ∘ v := by
    funext i
    have := a.ftc (v i)
    rw [c,map_zero,mul_zero] at this
    exact sub_eq_zero.mp this.symm
  have l := hv.map g a.left (left_base a s) (left_base a t)
  rw [hl] at l
  have r := hv.map g a.right (right_base a s) (right_base a t)
  rw [hr,e,l.unique (.zero ..),Arrow.bc_bc,
    f.bc_congr (ks := RingHom.id_comp s) (kt := RingHom.id_comp t) a.right_i,
    Arrow.bc_id] at r
  apply reg_vec reg
  rw [smul_zero]
  exact (hx.nsmul p).unique r

end Discrepancy

lemma solE_log (g : WTest p T) (f : Arrow X.base Y s t)
    {x : X.U.E.atPt s} {v : X.M T} (h : Faint (p : T) x) (l : X.Log x v) :
    X.solE H g f x = H.vec g t (X.lin H g f v) := by
  obtain ⟨w,d⟩ := X.exists_disc H g f h
  obtain ⟨u,l',e⟩ := d.2
  rw [e,d.vanishes,zero_add,l.unique l' g]

end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
