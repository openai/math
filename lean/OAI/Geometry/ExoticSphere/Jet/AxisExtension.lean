import OAI.Geometry.ExoticSphere.BigradedTrace.ExceptionalWeight
import OAI.Geometry.ExoticSphere.HorizontalDescent.RestorationCrossing
import OAI.Geometry.ExoticSphere.Jet.DiskComparison
import OAI.Geometry.ExoticSphere.JetCharts.LowDegreeDetection

/-!
Horizontal induction extends along a vertex axis, and the saddle filtration bounds the exceptional
layer of the resulting cofiber.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Jet
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

namespace AxisExtension

def horizontalInduction :=
  HorizontalDescent.horizontalComparison Slots.incidenceComparison.pair moduleLocalization

end AxisExtension

def axisExtension : AxisComparison.AxisComparisons vertexComparison :=
  AxisExtension.horizontalInduction.factorizations

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Jet
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

def saddleFiltration : ∀ i h, AxisComparison.FilteredComparison (axisExtension i h) :=
  Slots.incidenceComparison.ascent AxisExtension.horizontalInduction

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Jet
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

theorem exceptional_layer_bound :
    ∀ i h, AxisComparison.ExceptionalLayerBound (saddleFiltration i h) :=
  Slots.incidenceComparison.exceptionalLayerBound AxisExtension.horizontalInduction
    (Holonomy.coefficientLayers.binary moduleLocalization Holonomy.layer_bounds
        Holonomy.collar_cycles_independent)

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Jet
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords

def bridgeMaps : torusTurns.localized.SlotBaseChange :=
  (HorizontalDescent.horizontalComparison Slots.incidenceComparison.pair moduleLocalization).bridges

end Jet

end

end OAI.Geometry.ExoticSphere
