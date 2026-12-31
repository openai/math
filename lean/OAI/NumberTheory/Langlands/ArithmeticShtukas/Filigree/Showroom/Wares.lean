module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Seasoning

/-!
Seller specialization through any aligned finite showroom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree

open LatticeModifications LatticeModifications.Filigree Supply KH Orchard _root_.Filter

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {W : WireSys B.N} {t : Tree g K B W}

namespace Showroom

variable (s : Showroom t) (X : Col → g.clock.Color)
    (e : Seasoning (S := g.setup) g.d.order) (x : ∀ i, Gem (s.rise i) s.Pin)

def counter : Consulate g.setup W s.roster s.Pin where
  X := X
  hot i := {c | Iris (g := g) (t.o i).p (X c)}
  o i := t.o i
  turn i := t.turn i
  l i := t.scope i
  rise i := s.rise i
  floor := s.floor
  coffer i := ⟨x i, e.thrum (s.rise i) (by
    change s.shape.order false = _
    rw [s.fit i]; rfl)⟩
  hue := e.hue

variable {s X e x}

omit [VelocityKit] [Serre.Available] in
lemma swatch_iris (loc : t.Located)
    {i : s.roster} {f} (hot : (s.counter X e x).Hot i f) (u c) :
    Iris (g := g) (t.o i).p ((s.counter X e x).swatch f u c) := by
  unfold Consulate.swatch
  split
  · exact hot c ‹_›
  · refine Iris.short ?_ ?_ (e.rat u)
    · rw [loc.prime]
      exact i.val.property
    · exact ⟨⟨e.strict u, fun j => (e.short u j).1, fun _ _ => (e.short u _).2⟩,
        fun j => (e.short u j).2⟩

variable {D : Daylight g.setup} {H : ∀ {p} (l : g.setup.Scope p), Legend.Patch l}


lemma sale [HasDonors g K] [W.Attained] [W.Independent]
    (loc : t.Located) (gus : Gushing t) (air : CanopyAir t)
    (rd : s.Ready D (fun i => H (t.scope i))) {h : s.Targets} (hit : s.Hits h)
    {good : ∀ (o : Outpost B), g.setup.Scope o.p → Prop}
    (good_t : ∀ i, good (t.o i) (t.scope i))
    (env : Envoy D H good) (X) :
    ∃ v, s.Sale D (fun i => H (t.scope i)) X v := by
  obtain ⟨e⟩ := seasoning_exists (S := g.setup) g.d.nodup_order
  choose x cut foot pose using fun i => rd.radial i h
  let c := s.counter X e x
  suffices fc : c.Funded D (fun i => H (t.scope i)) by
    obtain ⟨v,_,hv⟩ := env c (fun i => good_t i.val) fc
    refine ⟨v,hv.zero, ?_⟩
    intro i _ _ _ _ T _ _ _ _ tint camp
    refine (hv.paid i ?_ camp).1
    exact tint.mono fun _ t' =>
      ⟨t'.iris,fun a ha => ⟨t'.fixed a ha,t'.falseSide a ha⟩⟩
  refine ⟨⟨.inr (g.pos 0)⟩, rd.finite.to_subtype, ?_, rd.sound, cut, ?_,
    fun _ _ _ => rfl, ?_, ?_⟩
  · apply count_draw
  · intro i j m
    have key (a : s.roster) : s.map.mask m.1 = ((x a).foot m).mask := by
      rw [foot]; rfl
    exact (key i).symm.trans (key j)
  · intro i f u hot
    exact canopy_fits (s.fit i) (swatch_iris loc hot u)
  intro i j f k u _ hi hj
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (f.image Prod.snd)
  let hub : Col := (k,n)
  have fresh : hub ∉ f := fun h' => hn (Finset.mem_image_of_mem Prod.snd h')
  refine ⟨hub,rfl,ite_eq_right fresh, ?_, ?_⟩
  · intro I U A z slots on _
    exact iridescent loc gus
      (fun h' => rd.apart i.property j.property h')
      (s.fit i) (s.fit j) (swatch_iris loc hi u) (swatch_iris loc hj u)
      (Finset.insert_nonempty _ _) ⟨on,by rw [slots,Finset.card_singleton]⟩
  · intro m
    obtain ⟨τ,φ,lit⟩ := s.lights hit air (insert hub f) m (c.swatch f u)
    have hear (d : s.roster) (hot : c.Hot d f) : c.Hears d f u hub m φ := by
      obtain ⟨z,xz,yz,screen⟩ := lit d (swatch_iris loc hot u)
      refine ⟨z,xz.trans (pose d m).symm, ?_,screen⟩
      change z.label = ((x d).foot m).base
      rw [foot]
      exact yz
    exact ⟨τ,φ,hear i hi,hear j hj⟩

end Showroom

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree
